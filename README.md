# Even-hole-free graphs always had bisimplicial vertices

[![Palomar](https://data.palomar-registry.org/badges/PALOMAR-2026-12-20-000093.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-20-000093)

> **Palomar submission:** the Palomar submission is a code-only snapshot
> and does not include the paper. For technical reasons the `paper/`
> directory is kept out of that submission. This README is kept unified
> with the full repository, so paper-related references are retained here
> and do not describe material present in the snapshot.

D.S. McNeil — a Lean 4 formalization and companion manuscript proving
both assertions of Addario-Berry, Chudnovsky, Havet, Reed and Seymour's
(2008) Theorem 1.2.

## Result and provenance

In every finite even-hole-free simple graph, the antineighbourhood
of any non-dominating hole or any non-dominating clique of size at most
two contains a vertex bisimplicial in the original graph. A hole is
an induced cycle of length at least four; bisimpliciality means that
the open neighbourhood is the union of two cliques. Empty-clique
protection gives Reed's conjecture for nonempty graphs.

The [2008 paper](https://doi.org/10.1016/j.jctb.2007.12.006) stated both
assertions. Its [2020 corrigendum](https://doi.org/10.1016/j.jctb.2020.02.001)
acknowledged the defect in the hole induction proof.
[Chudnovsky and Seymour (2023)](https://doi.org/10.1016/j.jctb.2023.02.009)
proved the clique assertion. This work adapts local techniques from both
papers but uses neither the 2023 theorem nor its decomposition machinery.
The principal contribution is the hole assertion; re-establishing the
clique assertion gives a self-contained simultaneous proof.

## Statement of record

[Challenge.lean](Challenge.lean) is independent of the production
proof, with deliberate placeholders. [Solution.lean](Solution.lean)
imports the actual proof. [comparator.json](comparator.json) selects:

| Mathematical result | Lean declaration |
|---|---|
| 2008 Theorem 3.1; thm:hole-induction | [`EvenHoleFreeGraphs.hole_protection_induction`](EvenHoleFreeGraphs/Main.lean) |
| 2008 Theorem 1.2(1); thm:main(1) | [`EvenHoleFreeGraphs.hole_protection`](EvenHoleFreeGraphs/Main.lean) |
| 2008 Theorem 1.2(2); 2023 Theorem 1.2; thm:main(2) | [`EvenHoleFreeGraphs.clique_protection`](EvenHoleFreeGraphs/Main.lean) |
| 2008 Theorem 1.2; thm:main | [`EvenHoleFreeGraphs.simultaneous_protection`](EvenHoleFreeGraphs/Induction/Finish.lean) |
| 2008 Theorem 1.1; cor:reed | [`EvenHoleFreeGraphs.exists_bisimplicial`](EvenHoleFreeGraphs/Induction/Finish.lean) |

The smaller-order hypothesis is discharged in the four unconditional
targets. No additional graph-class hypothesis is intended.

## Proof architecture

At each order, first prove the hole assertion, then edge protection,
then singleton and empty-clique protection. The edge step uses the
hole assertion at the current order. Strong induction completes the proof.

- Supporting tools include deletion witnesses, domination by induced paths,
  contact convexity, even bridges, gate activation and restoration.
- Hole step: see below. An exterior clique join, then two adjacent
  markers, give a smaller graph whose pivot leads to strict hat descent.
- Edge step: see below. Two separate reductions show that the exclusive
  sides are cliques; a clique separator argument then finishes.
- Assembly: derive singleton and empty protection and discharge the
  smaller-order hypothesis by strong induction.

### Hole step

Let `H` be the protecting hole and `M` its antineighbourhood, and suppose
that `M` is nonempty but no vertex of `M` is bisimplicial in `G`.

Preliminary counterexample reductions establish that `M` is connected,
every attachment has a neighbour in `M`, and hats exist. All hats have
the same base edge on `H`, which permits a common rim normalization
([CounterexampleData](EvenHoleFreeGraphs/Hole/CounterexampleData.lean),
[HatRim](EvenHoleFreeGraphs/Hole/HatRim.lean)).

1. **Classify attachments.** A vertex outside `H` with a neighbour in `H`
   is a leaf, a hat or a large attachment. A hat has exactly two
   neighbours in `H`, and they are adjacent. The parity of routes along
   `H` from the hats splits the leaves, and also the large attachments,
   into an even and an odd class. No hat is adjacent to an odd large
   attachment.
2. **Clique join.** Delete `H` and add every edge between the hats and the
   odd large attachments. The large attachments already form a clique.
   Routes along the deleted hole certify the parity of exterior induced
   paths with interior in `M` and the leaves: even between a hat and an
   odd large attachment; odd between nonadjacent hats, and between a hat
   and a nonadjacent even large attachment. These parities show that the
   joined graph is even-hole-free
   ([ExteriorJoin](EvenHoleFreeGraphs/Hole/ExteriorJoin.lean)).
3. **Two markers.** Only then add adjacent markers `p` and `q`. Marker `p`
   sees the hats, the even leaves and all large attachments; `q` sees the
   odd leaves and all large attachments. The completed graph `J` is
   even-hole-free, has fewer vertices than `G`, and the antineighbourhood
   of `pq` in `J` is exactly `M`
   ([Completion](EvenHoleFreeGraphs/Hole/Completion.lean),
   [GoodFamily](EvenHoleFreeGraphs/Hole/GoodFamily.lean)).
4. **Pivot and claw.** Smaller-order protection of `pq` gives vertices of
   `M` bisimplicial in `J`. Among them choose a pivot `f` with fewest hat
   neighbours, breaking ties by inclusion-minimal closed neighbourhood in
   `G`. The five-wheel descent argument then excludes a five-wheel centred
   at `f` in `G`. Since `f` is not bisimplicial in `G`, there is a claw at
   `f` in `G`. Edges at `f` are the same in `G` and `J`, and `J` has no
   claw at `f`, so two leaves of the claw must be a pair newly joined in
   step 2: a hat `y` and an odd large attachment `k`. The attachment
   geometry puts the third leaf `b` in `M`
   ([MinimumHatPivot](EvenHoleFreeGraphs/Hole/MinimumHatPivot.lean)).
5. **Restriction and descent.** The claw supplies the data for this step.
   The joined pair `yk` is an edge of `J`, and `b` misses both ends. Take
   the component of the antineighbourhood of `yk` in `J` that contains
   `b`, and let `T` be its set of vertices in `M`. The boundary argument
   selects an end `a` of `yk`. Restrict `J` to `T` together with all
   vertices outside the antineighbourhood of `pa`, so that the
   antineighbourhood of `pa` becomes exactly `T`. The restriction is still
   strictly smaller than `G`, so smaller-order protection applies. It
   gives a vertex `v` of `T` bisimplicial in the restriction. If `v` sees
   `f`, restoration anchored at `f` makes `v` bisimplicial in `J`. Otherwise
   the boundary argument shows that the restriction retains every
   neighbour of `v` in `J`, so bisimpliciality lifts directly.
   Every hat neighbour of a vertex of `T` is a hat neighbour of `f`,
   while `y` sees `f` but no vertex of `T`. Thus `v` has strictly fewer
   hat neighbours than `f`, a contradiction
   ([Finish](EvenHoleFreeGraphs/Hole/Finish.lean)).

### Edge step

Let `xy` be the protecting edge and `M` its antineighbourhood, and suppose
that `M` is nonempty but no vertex of `M` is bisimplicial in `G`. The
support of an attachment is its set of neighbours in `M`. An exclusive
side consists of the attachments that see one end of `xy` but not the
other. Preliminary counterexample reductions establish that `M` is
connected, every attachment has a nonempty proper support in `M`, and
both exclusive sides are nonempty
([CounterexampleData](EvenHoleFreeGraphs/Edge/CounterexampleData.lean)).

Suppose that the side at `x` is not a clique. Call a member nonuniversal
if it misses another member of that side, and let `U` be the union of the
supports of the nonuniversal members. Each attachment exclusive to `y` is
either complete to `U` (plus) or anticomplete to `U` (minus). There are two
separate reductions
([NoncliqueSide](EvenHoleFreeGraphs/Edge/NoncliqueSide.lean)).

- **Some opposite attachment is minus: marker replacement.** Its support
  meets a component `T` of the graph induced on `M` after removal of the
  gate set (the vertices of `M` outside `U` that are complete to `U`).
  This component is disjoint from and anticomplete to `U`. Retain `T`, all
  its neighbours and `y`. Choose `u` in `U` and introduce one marker `r`,
  adjacent precisely to the retained vertices that see `x` or `u` in `G`.
  Parity certificates using omitted vertices and paths show that the
  replacement graph is even-hole-free. It is strictly smaller than `G`,
  and the antineighbourhood of the new protecting edge `ry` is exactly `T`
  ([ProtectorReplacement](EvenHoleFreeGraphs/Edge/ProtectorReplacement.lean)).
- **All opposite attachments are plus: protect an existing edge.** No
  marker is added. Choose a nonuniversal attachment `a` and a vertex `u`
  in its support, so that `au` is already an edge of `G`. Let `T` be the
  set of vertices of `M` other than `u` that miss `u`. It is nonempty
  because no vertex of `M` is adjacent to all the others. In this case `U`
  is a clique, so `T` is disjoint from `U` and also misses `a`. Every
  vertex outside `T` with a neighbour in `T` is in `{a,u}` or sees `a` or
  `u`. Retain `a`, `u`, `T` and all neighbours of `T`. This omits `x`, and
  the antineighbourhood of `au` in the smaller graph is exactly `T`
  ([AllPlusCompression](EvenHoleFreeGraphs/Edge/AllPlusCompression.lean)).

In both cases smaller-order protection gives a vertex of `T` bisimplicial
in the smaller graph. Its whole neighbourhood in `G` was retained, and
adjacency between retained original vertices is unchanged. Restricting the
smaller graph's two-clique cover to the original neighbours therefore
shows that the witness is bisimplicial in `G`, a contradiction. Hence the
side at `x` is a clique, and by symmetry so is the side at `y`.

Next, show that the common attachments form a clique. A hypothetical
nonadjacent pair of common attachments yields a neutral support pair
`s,t` that dominates `M`. Both exclusive support unions are then complete
to `s,t`. Taking a component of the residual missed by `s` gives a
nonempty region protected by an existing edge between `s` and its common
attachment. The boundary conditions permit smaller-order protection
and restoration, giving a contradiction
([CommonClique](EvenHoleFreeGraphs/Edge/CommonClique.lean)).

There exists a common attachment with no neighbour on either exclusive
side. Among such attachments choose `c` with inclusion-maximal support.
In `G − c`, smaller-order protection of `xy` gives a bisimplicial
vertex `m` in `M`. It must see `c` in `G`, since otherwise it would remain
bisimplicial in `G`. Thus `m` lies in the support of `c`
([NeutralSplit](EvenHoleFreeGraphs/Edge/NeutralSplit.lean)).

Use `c` and `m` to construct a clique separator in the graph induced
by the residual and the two exclusive attachment families. The separator
consists of the support of `c` and a two-sided boundary `T`
([NeutralCut](EvenHoleFreeGraphs/Edge/NeutralCut.lean)).

Choose a covering vertex `p` in `T` before selecting the retained side.
The covering property ensures that every residual vertex outside the
separator having neighbours both in `T` and among the common attachments
is adjacent to `p`. A residual vertex outside the closed neighbourhood
of `p` determines which side to retain.

Retain that side, the separator, the common attachments contacting the
retained residual, and the corresponding original protector endpoint,
say `y`. Join `T` to the retained common attachments and `y`, creating
the new protecting edge `py`. Parity certificates using omitted vertices
and paths establish that this strictly smaller graph is even-hole-free.

Smaller-order protection of `py` supplies a bisimplicial witness in the
retained side belonging to `M`. Every original neighbour of the witness
is retained. Moreover, because the witness misses both `p` and `y`, the
covering property prevents its original neighbourhood from meeting both
join classes. Consequently no added edge changes adjacency within its
original neighbourhood, and its two-clique cover transfers to `G`, a
contradiction
([Finish](EvenHoleFreeGraphs/Edge/Finish.lean),
[JoinRestriction](EvenHoleFreeGraphs/Induction/JoinRestriction.lean)).

### Singleton and empty protectors

Singleton protection either reduces directly to edge protection or
applies smaller-order induction to the antineighbourhood of the
singleton, restoring a clique of neighbours complete to that
antineighbourhood. Empty-clique protection follows from singleton
protection unless the graph is complete, when any vertex is
bisimplicial
([Finish](EvenHoleFreeGraphs/Induction/Finish.lean)).

Detailed lemma correspondence is in the generated manuscript index,
`paper/LEAN_CORRESPONDENCE.md`.

## Navigation

The production modules are organized under
[Core](EvenHoleFreeGraphs/Core), [Connectors](EvenHoleFreeGraphs/Connectors),
[Construction](EvenHoleFreeGraphs/Construction), [Hole](EvenHoleFreeGraphs/Hole),
[Edge](EvenHoleFreeGraphs/Edge) and [Induction](EvenHoleFreeGraphs/Induction).
[Main.lean](EvenHoleFreeGraphs/Main.lean) is the principal entry point.

Manuscript links below point into `paper/`, which code-only snapshots omit.

- [Manuscript guide](paper/README.md)
- [Generated correspondence](paper/LEAN_CORRESPONDENCE.md)
- [Known deviations](paper/LEAN_DEVIATIONS.md)
- [Structured metadata](formalization.yaml)

## Verification

The Lean toolchain and Mathlib dependency are pinned in `lean-toolchain`
and `lake-manifest.json`.

Run every command from the repository root. Lean is installed by elan from
`lean-toolchain`; Mathlib comes from the pinned cache.

### Build the package

```sh
lake exe cache get        # prebuilt Mathlib; avoids compiling it from source
lake build                # default targets: EvenHoleFreeGraphs and Solution
lake build Challenge      # the statement of record (placeholders, see below)
lake build Validation     # semantic validation library (opt-in, not a default target)
```

On a machine with limited memory, build one target at a time rather than
running the full package build.

### Lean audits

```sh
lake env lean scripts/audit_simultaneous.lean > audit.log 2>&1
python3 -u scripts/check_axioms.py audit.log   # permitted axioms only
lake env lean Validation/Audit.lean            # axioms of the validation tests
bash scripts/verify-comparator.sh              # Comparator, paranoid mode
```

`check_axioms.py` fails unless every audited root prints and depends only on
propext, Classical.choice and Quot.sound. The Comparator needs its own install
and a bubblewrap binary: set `COMPARATOR_BWRAP` to one, for example one built by
`bash scripts/ci/install_bwrap.sh <absolute-dir>`. The Challenge placeholders
do not belong to the production proof.

Kernel dependency inventory (run after `lake build`):

```sh
python3 -u scripts/audit_dependencies.py --output dependency_audit.json
```

By default this runs `lake env lean`. To use a resource-control wrapper,
pass `--lean-command 'lake env /path/to/leancap lean'`. The report records the checkout
revision and whether it is clean. `--save-raw FILE` keeps the Lean export for
replay with `--raw FILE`.

Manuscript correspondence check (needs `paper/`):

```sh
python3 scripts/audit_manuscript.py --check
```

### Python tests

```sh
python3 -m pip install -r requirements-dev.txt   # pytest
python3 -m pytest scripts                        # audit tooling; no Lean needed
python3 -m pytest paper/figures                  # if paper/ is present
```

### Paper

```sh
bash paper/build.sh
```

This builds `paper/main.pdf`, including the figure PDFs. It needs `rsvg-convert`
(Debian/Ubuntu: `librsvg2-bin`) and `latexmk`; Inkscape is optional and enables
the label layout check. See [paper/README.md](paper/README.md).

### Scope of verification

The Comparator and kernel audits exercise the production proof, not the
manuscript. The permitted axioms are propext, Quot.sound and Classical.choice.

Verification results apply only to the revision checked; record the commit
SHA with any verification result. The manual statement audit supplements,
but does not replace, Comparator.

## Mathematical boundary

[EvenHoleFreeGraphs/Boundary](EvenHoleFreeGraphs/Boundary) gives explicit counterexamples
to important strengthenings of the main results and to unjustified
neighbourhood restoration. It is part of the ordinary Lean library,
but outside the headline theorem dependency closure. It is distinct from Validation.
All seven principal Boundary results are linked to numbered manuscript examples
in the [correspondence index](paper/LEAN_CORRESPONDENCE.md). The default kernel
dependency audit includes manuscript-linked Boundary statements as independent
roots, without changing the individual principal proof closures.

## Semantic validation

[Validation/](Validation/README.md) is a separate, opt-in library which
imports the Challenge definitions (not the production proofs).
It uses explicit graph fixtures and independent finite certificates for
holes, parity, neighbourhoods, two-clique covers and protection. Run:

```sh
lake build Validation
lake env lean Validation/Audit.lean
```

The Validation suite must be built and audited at each revision it is
cited for; its representative axiom audit must not depend on the Challenge
placeholders. It supplements the statement audit and Comparator rather
than replacing them.

## Release and licensing

This repository holds both Lean and manuscript sources; code-only snapshots omit `paper/`.
The original material outside `paper/` is licensed under
[Apache-2.0](LICENSE); the original manuscript and its source bundle
in `paper/` are licensed under [CC BY 4.0](paper/LICENSE).
The grants apply to the extent the relevant rights subsist and can
be licensed by the author. See [LICENSING.md](LICENSING.md) for scope
and third-party exceptions.

A code-only snapshot excludes the paper.

## AI assistance

Extensive AI-assisted mathematical exploration, formalization and
manuscript development were directed and reviewed by the author.
See the manuscript declaration and formalization.yaml for details.
The author takes responsibility for the claims and presentation.
