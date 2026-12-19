module

import Solution
import EvenHoleFreeGraphs.Boundary

/-! Axiom audit for the main simultaneous induction in `Solution`, together with
the sharpness examples. Each `#print axioms` should report only the standard
axioms, with no `sorryAx`. -/

#print axioms EvenHoleFreeGraphs.holeConclusion_of_smaller
#print axioms EvenHoleFreeGraphs.edgeConclusion_of_smaller
#print axioms EvenHoleFreeGraphs.singletonConclusion_of_smaller
#print axioms EvenHoleFreeGraphs.emptyConclusion_of_smaller
#print axioms EvenHoleFreeGraphs.cliqueConclusion_of_smaller
#print axioms EvenHoleFreeGraphs.simultaneous_step
#print axioms EvenHoleFreeGraphs.simultaneous_protection
#print axioms EvenHoleFreeGraphs.hole_protection_of_smaller
#print axioms EvenHoleFreeGraphs.exists_bisimplicial

#print axioms EvenHoleFreeGraphs.hole_protection_induction
#print axioms EvenHoleFreeGraphs.hole_protection
#print axioms EvenHoleFreeGraphs.clique_protection

#print axioms EvenHoleFreeGraphs.Boundary.clique_size_three_fails
#print axioms EvenHoleFreeGraphs.Boundary.chorded_cycle_protector_fails
#print axioms EvenHoleFreeGraphs.Boundary.squareFree_not_enough
#print axioms EvenHoleFreeGraphs.Boundary.squareFree_edge_protection_fails
#print axioms EvenHoleFreeGraphs.Boundary.odd_hole_protection_without_EHF_fails
#print axioms EvenHoleFreeGraphs.Boundary.dominating_hole_no_witness
#print axioms EvenHoleFreeGraphs.Boundary.unchanged_neighbors_not_enough
