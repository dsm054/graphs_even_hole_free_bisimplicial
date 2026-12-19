#!/usr/bin/env python3
"""Audit project-local kernel declaration dependencies, not source imports.

Run after a capped lake build from the repository root. The report contains
complete declaration inventories and root memberships; no Lean proof modules
are modified.

Method: a generated Lean file in a temporary directory imports every module
under EvenHoleFreeGraphs/, appends scripts/dependency_graph.lean.in and runs it
on the requested roots. The kernel records are read back, so proof bodies are
included. Each dependency edge is "value" (proof body), "type", or
"structural".

Usage (from the repository root):
    python3 scripts/audit_dependencies.py [--output FILE] [--root LABEL=DECL ...]
        [--lean-command CMD] [--raw FILE | --save-raw FILE]

Options:
  --output      JSON report path. Default: dependency_audit.json in the
                current directory.
  --root        Replace the default roots. Repeat for several. LABEL is the
                report key; DECL may omit the EvenHoleFreeGraphs. prefix.
                Default: DEFAULT_ROOTS plus one root per Boundary statement
                annotated in the manuscript.
  --lean-command
                Command prefix; the generated .lean file is appended.
                Default: "lake env lean". Supply a custom prefix for resource limits.
  --raw         Parse a previously saved export instead of running Lean. The
                report is marked raw_reused: true.
  --save-raw    Write the Lean export to FILE for later --raw reuse.

Raw export format: one record per line, each starting with the literal tag
AUDIT followed by a tab. Other lines (Lean messages) are ignored.
    MODULE   <module>
    DECL     <name> <module> <kind>          kind e.g. theorem, inductive, constructor
    EDGE     <source> <target> <relation>    relation: type | value | structural
    ROOT     <name>
    AXIOM    <root> <axiom>
    MISSING  <source> <target>               kernel constant absent: the run fails
    DONE                                     required exactly once; its absence
                                             means the output was truncated
Malformed records, duplicate declarations, unknown relations and dangling
names all abort the run.

Report (JSON): per-root closures and counts with axioms, union and
outside-union counts, pairwise branch overlap, the full inventory with root
memberships, local edges, and provenance: checkout_revision (git HEAD),
checkout_status (porcelain lines), raw_reused. audit_manuscript_dependencies.py
refuses reports whose provenance is stale, unless it is given --allow-stale.

Exit status: nonzero if Lean fails (its output is printed) or any validation
check fails.
"""

import argparse
from collections import Counter, defaultdict
import json
from pathlib import Path
import re
import shlex
import subprocess
import tempfile

from lean_annotations import source_annotations


DEFAULT_ROOTS = {
    "main": "hole_protection_induction",
    "simultaneous": "simultaneous_protection",
    "hole": "holeConclusion_of_smaller",
    "hole_protection_of_smaller": "hole_protection_of_smaller",
    "edge": "edgeConclusion_of_smaller",
    "singleton": "singletonConclusion_of_smaller",
    "empty": "emptyConclusion_of_smaller",
    "clique": "cliqueConclusion_of_smaller",
    "step": "simultaneous_step",
    "bisimplicial": "exists_bisimplicial",
    "hole_protection": "hole_protection",
    "clique_protection": "clique_protection",
}
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
# Compare the two production branches.
BRANCHES = ("hole", "edge")


def closure(edges: dict[str, set[str]], roots: list[str]) -> set[str]:
    """Traverse the local graph, including roots and terminating on cycles."""
    seen = set()
    pending = list(roots)
    while pending:
        name = pending.pop()
        if name not in seen:
            seen.add(name)
            pending.extend(edges.get(name, set()) - seen)
    return seen


def parse_export(raw: str) -> dict:
    """Read the Lean export; reject partial output and dangling local edges."""
    modules, roots = set(), set()
    declarations = {}
    edges = defaultdict(set)
    typed_edges = set()
    axioms = defaultdict(set)
    missing = []
    done = 0
    for line in raw.splitlines():
        if not line.startswith("AUDIT\t"):
            continue
        tag, *fields = line.split("\t")[1:]
        match tag, fields:
            case "MODULE", [name]:
                modules.add(name)
            case "DECL", [name, module, kind]:
                if name in declarations:
                    raise ValueError(f"Duplicate declaration: {name}")
                declarations[name] = {"module": module, "kind": kind}
            case "EDGE", [source, target, relation]:
                if relation not in {"type", "value", "structural"}:
                    raise ValueError(f"Unknown relation: {relation}")
                edges[source].add(target)
                typed_edges.add((source, target, relation))
            case "ROOT", [name]:
                roots.add(name)
            case "AXIOM", [name, axiom]:
                axioms[name].add(axiom)
            case "MISSING", [source, target]:
                missing.append((source, target))
            case "DONE", []:
                done += 1
            case _:
                raise ValueError(f"Malformed audit record: {line}")
    if done != 1 or not declarations:
        raise ValueError("Incomplete or empty Lean dependency export")
    if missing:
        raise ValueError(f"Missing kernel constants: {missing[:10]}")
    names = set(declarations)
    dangling = (set(edges) | set().union(*edges.values()) | roots) - names
    if dangling:
        raise ValueError(f"Dangling local names: {sorted(dangling)[:10]}")
    if any(d["module"] not in modules for d in declarations.values()):
        raise ValueError("Declaration origin outside imported module inventory")
    if set(axioms) - roots:
        raise ValueError("Axiom output for an unrequested root")
    return {
        "modules": modules,
        "roots": roots,
        "declarations": declarations,
        "edges": edges,
        "typed_edges": typed_edges,
        "axioms": axioms,
    }


def verify_shared_certificates(data: dict) -> None:
    """Guard against accidentally auditing theorem types without proof bodies.

    These expected proof-body dependencies witness the use of shared
    certificates. Review the checks whenever those dependencies change.
    """
    expected = {
        ("EvenHoleFreeGraphs.joined_paths_odd", "EvenHoleFreeGraphs.joined_paths_hole", "value"),
        ("EvenHoleFreeGraphs.two_paths_hole_exact", "EvenHoleFreeGraphs.joined_paths_hole", "value"),
        ("EvenHoleFreeGraphs.two_paths_hole", "EvenHoleFreeGraphs.two_paths_hole_exact", "value"),
    }
    missing = expected - data["typed_edges"]
    if missing:
        raise ValueError(f"Expected proof-body edges absent: {sorted(missing)}")


def summarize(names: set[str], declarations: dict[str, dict]) -> dict:
    """Count kernel declarations by kind and module."""
    return {
        "declarations": len(names),
        "theorems": sum(declarations[n]["kind"] == "theorem" for n in names),
        "by_kind": dict(sorted(Counter(declarations[n]["kind"] for n in names).items())),
        "by_module": dict(sorted(Counter(declarations[n]["module"] for n in names).items())),
    }


def report(data: dict, roots: dict[str, str]) -> dict:
    """Compute closures, exclusive/shared branch counts and unused inventories."""
    declarations = data["declarations"]
    if set(roots.values()) != data["roots"]:
        raise ValueError("Lean did not audit exactly the requested roots")
    closures = {label: closure(data["edges"], [name]) for label, name in roots.items()}
    union = set().union(*closures.values())
    branches = {k: closures[k] for k in BRANCHES if k in closures}
    memberships = defaultdict(list)
    for label, names in closures.items():
        for name in names:
            memberships[name].append(label)
    result = {
        "modules": sorted(data["modules"]),
        "total": summarize(set(declarations), declarations),
        "root_results": {
            label: {
                "root": roots[label],
                **summarize(names, declarations),
                "axioms": sorted(data["axioms"][roots[label]]),
                "nonstandard_axioms": sorted(data["axioms"][roots[label]] - STANDARD_AXIOMS),
            }
            for label, names in closures.items()
        },
        "union": summarize(union, declarations),
        "outside_root_union": summarize(set(declarations) - union, declarations),
        "branch_overlap": {
            "branches": list(branches),
            "shared_by_all": summarize(
                set.intersection(*branches.values()) if branches else set(), declarations
            ),
            "exclusive": {
                label: summarize(
                    names - set().union(*(ns for k, ns in branches.items() if k != label)),
                    declarations,
                )
                for label, names in branches.items()
            },
            "pairwise": {
                a: {b: summarize(aa & bb, declarations) for b, bb in branches.items()}
                for a, aa in branches.items()
            },
        },
        "inventory": {
            name: {**info, "roots": sorted(memberships[name])}
            for name, info in sorted(declarations.items())
        },
        "outside_root_union_names": sorted(set(declarations) - union),
        "local_edges": [list(edge) for edge in sorted(data["typed_edges"])],
    }
    if "assembly" in closures:
        outside = set(declarations) - closures["assembly"]
        result["outside_assembly"] = summarize(outside, declarations)
        result["outside_assembly_names"] = sorted(outside)
    return result


def project_modules(repo: Path) -> list[str]:
    """List all retained project proof modules."""
    return sorted(
        ".".join(p.relative_to(repo).with_suffix("").parts)
        for p in (repo / "EvenHoleFreeGraphs").rglob("*.lean")
    )


def default_roots(repo: Path) -> dict[str, str]:
    """Include manuscript-linked sharpness results as independent roots."""
    return DEFAULT_ROOTS | {
        f"boundary:{item.name.removeprefix('EvenHoleFreeGraphs.Boundary.')}": item.name
        for item in source_annotations(repo)
        if item.role == "statement"
        and item.path.startswith("EvenHoleFreeGraphs/Boundary/")
    }


def main() -> None:
    """Load all project modules and print a JSON dependency report."""
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path, default=Path("dependency_audit.json"))
    parser.add_argument(
        "--root", action="append", metavar="LABEL=DECL",
        help="Override the default roots (repeat); declarations may omit EvenHoleFreeGraphs.",
    )
    parser.add_argument(
        "--lean-command", default="lake env lean",
        help="Command prefix, followed by the generated Lean file. Default: lake env lean.",
    )
    parser.add_argument("--raw", type=Path, help="Reuse a complete previously captured Lean export.")
    parser.add_argument("--save-raw", type=Path, help="Save Lean export for repeat analysis.")
    args = parser.parse_args()
    repo = args.repo.resolve()
    if args.root:
        roots = dict(item.split("=", 1) for item in args.root)
    else:
        roots = default_roots(repo)
    roots = {
        k: v if v.startswith("EvenHoleFreeGraphs.") else "EvenHoleFreeGraphs." + v
        for k, v in roots.items()
    }
    if any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.]*", n) for n in roots.values()):
        parser.error("Invalid root name; use qualified Lean declaration identifiers.")
    modules = project_modules(repo)
    if args.raw:
        raw = args.raw.read_text()
    else:
        # Legacy import mode is deliberate; do not add a module header.
        body = (repo / "scripts/dependency_graph.lean.in").read_text()
        names = ", ".join(chr(96) * 2 + n for n in sorted(set(roots.values())))
        source = "\n".join(f"import {m}" for m in modules) + "\n" + body
        source += f"\nset_option maxHeartbeats 0\nrun_cmd DependencyAudit.emit #[{names}]\n"
        # Keep the generated script outside the tracked tree.
        with tempfile.TemporaryDirectory(prefix=".dependency-audit-", dir=repo) as tmp:
            path = Path(tmp) / "AuditDependencies.lean"
            path.write_text(source)
            proc = subprocess.run(
                [*shlex.split(args.lean_command), str(path)],
                cwd=repo, text=True, capture_output=True,
            )
            if proc.returncode:
                raise SystemExit(proc.stdout + proc.stderr)
            raw = proc.stdout
    if args.save_raw:
        args.save_raw.write_text(raw)
    data = parse_export(raw)
    if set(modules) != data["modules"]:
        raise ValueError("Imported modules differ from source inventory; rebuild or check raw export")
    verify_shared_certificates(data)
    result = report(data, roots)
    result["checkout_revision"] = subprocess.check_output(
        ["git", "-C", str(repo), "rev-parse", "HEAD"], text=True
    ).strip()
    result["checkout_status"] = subprocess.check_output(
        ["git", "-C", str(repo), "status", "--porcelain", "--untracked-files=all"], text=True
    ).splitlines()
    result["raw_reused"] = bool(args.raw)
    args.output.write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
    print(f"Report: {args.output} ({result['total']['declarations']} kernel declarations)")
    for label, row in result["root_results"].items():
        print(f"{label:24} {row['declarations']:6} declarations "
              f"{row['theorems']:6} theorems  {', '.join(row['nonstandard_axioms']) or 'standard axioms only'}")
    print(f"Outside root union: {result['outside_root_union']['declarations']} declarations")


if __name__ == "__main__":
    main()
