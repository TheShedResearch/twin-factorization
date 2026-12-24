# divjac — Jacobians (sandpile groups) of divisibility graphs

Companion software to *Twin factorization and the critical groups of divisibility graphs* (paper/divjac.pdf).

## Install
    pip install -e .            # needs numpy, sympy, python-flint
    pip install pytest && pytest -q tests

## Use
    python -m divjac tau divisor 2000            # exact spanning-tree count via TwinReduce (digits + time)
    python -m divjac tau divisor 2000 --direct   # same, plain FLINT determinant (baseline)
    python -m divjac ranks gaussian 500 --primes 2,3,5,7
    python -m divjac split divisor 54            # exact splitting test of the twin extension

    from divjac import graphs, fibres, twin_reduce
    from divjac.invariants import reduction_det, det
    M = graphs.divisor(300)
    red = twin_reduce(M, families=fibres.divisor_families(300))
    assert abs(det(M)) == abs(reduction_det(red))

## Modules
- `graphs`     reduced Laplacians: divisor D_n, polynomial divisor graphs over F_q, Gaussian ideals, coprime, hyperbola (ij<=n), Erdos–Renyi, Sierpinski
- `fibres`     prime classes r_m(n), fibre families, gadget matrices G_m, weighted family A^(w)
- `twinreduce` TwinReduce: theorems T-F / T-F' (exact sequence 0 -> (+)coker(B-W)^(r-1) -> coker S -> coker Q -> 0)
- `invariants` det, corank mod p, invariant factors (FLINT)
- `splitting`  exact splitting test (Miyata) restricted to primes dividing gcd(|Sub|,|R|)

## Scripts
- `scripts/splitting_survey.py N`  splitting of the twin extension for composite n <= N (output: splitting_survey.json)

## Limits
Pure-Python reduction: up to ~8x FLINT's memory on dense graphs. Block twins must be supplied (automatic detection only for vertex twins).

The `split` command is defined only for the divisor graph (prime-fibre families); for other graphs it exits with a
message. Call `splitting.split_report` with explicit families or `vertex_twins=True` instead.

Group reports (`split_report`) use one simultaneous level of twins and need a nonsingular matrix. Nested passes of
`twin_reduce` are valid for determinants; their kernels form a filtration, not a direct sum (`Reduction.levels`).
Supplied block families must be uncoupled (W = 0). Coupled blocks are covered by the theorem but not by this code.
