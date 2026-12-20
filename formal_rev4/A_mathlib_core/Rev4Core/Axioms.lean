import Rev4Core
/-! Axiom report for every Revision 4 candidate result in this project. -/
-- Thm 3.7(b), gcd form
#print axioms TwinSplit.exists_retraction_of_coprime
#print axioms TwinSplit.splitOfCoprime
-- weighted gadget and nesting (Lemma 4.1, all weights)
#print axioms DivGraph.Aw_two
#print axioms DivGraph.fibW_block
#print axioms DivGraph.det_step
#print axioms DivGraph.eventually_two_primes_class
#print axioms DivGraph.exists_dvd_det_Aw
-- Thm 5.3 / 5.4 divisibility clauses
#print axioms DivGraph.every_prime_dvd_some_gm
#print axioms DivGraph.eventually_prime_dvd_gm
-- several twin families at once (abstract)
#print axioms MultiTwin.dvec_mulVec
#print axioms MultiTwin.forced_kernel
#print axioms MultiTwin.corank_bound
#print axioms MultiTwin.detect
#print axioms MultiTwin.multi_twin_subgroup
-- Thm 4.2, all classes at once
#print axioms DivGraph.forced_subgroup_all
#print axioms DivGraph.corank_all
#print axioms DivGraph.rkp_coker_eq_cork
#print axioms DivGraph.rank_all
-- Thm 5.3, rank growth
#print axioms DivGraph.rank_ge_rr
#print axioms DivGraph.rank_growth
#print axioms DivGraph.rank_tendsto_atTop
-- Thm 5.5, conditional on the explicit hypothesis `ShortIntervalPrimes`
#print axioms DivGraph.cork3_Gm
#print axioms DivGraph.rank3_lower
#print axioms DivGraph.rank3_huxley
-- Thm 5.2, orbit criterion for finite posets
#print axioms PosetOrbit.fibred_block
#print axioms PosetOrbit.step_singular
#print axioms PosetOrbit.orbit_criterion
#print axioms PosetOrbit.orbit_cork
#print axioms PosetOrbit.laplacian_corank_two
#print axioms PosetOrbit.depth_periodic
