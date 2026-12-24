"""divjac: Jacobians (sandpile/critical groups) of divisibility-type graphs.

Main entry points
  graphs      reduced Laplacians of divisor, polynomial, Gaussian-ideal, coprime, hyperbola, random, Sierpinski graphs
  fibres      prime-fibre twin families, gadget matrices G_m = A_weighted(m, 1), which is A_m^(2) in
              the paper's weight notation, and the weighted family A_P^(w)
  twinreduce  TwinReduce (theorems T-F, T-F'): exact extension 0 -> (+)coker(B-W)^(r-1) -> coker S -> coker Q -> 0
  invariants  determinant, p-rank, invariant factors (FLINT)
  splitting   exact splitting test (Miyata) and the gcd criterion
"""
__version__ = "1.1.1"
from .twinreduce import twin_reduce, Reduction
