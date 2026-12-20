"""TwinReduce — theorems T-F / T-F'.

Conditions: the determinant identity and the similarity behind it hold for every integer S. The exact sequence needs
det Q != 0 (S = [[1,-1],[-1,1]] has coker S = Z, which does not contain coker(B-W) = Z/2).

Nested passes: each pass is a reduction of the PREVIOUS quotient. The determinant identity survives any number of
passes, but the kernels of successive passes only give a filtration of ker(coker S -> coker Q), not a direct sum.
`Reduction.levels` keeps the passes apart; only a one-level reduction describes a direct-sum subgroup.

Let S have twin blocks F_1..F_r (identical diagonal block B, identical pairwise coupling W between twins, identical
row coupling F and column coupling E to the rest). Then, with Q = [[A, E], [r F, B + (r-1) W]],
    0 -> coker(B - W)^(r-1) -> coker(S) -> coker(Q) -> 0      (exact if det Q != 0; need not split),
    det S = det(B - W)^(r-1) * det Q,
    rank_p coker S = rank_p coker Q   whenever p does not divide det(B - W).
"""
from collections import defaultdict
from dataclasses import dataclass, field

@dataclass
class Reduction:
    factors: list = field(default_factory=list)   # list of (matrix B-W as list of lists, multiplicity r-1)
                                                  # FLAT list for determinants; not a subgroup list if nested
    Q: list = field(default_factory=list)         # reduced matrix (list of lists)
    kept: list = field(default_factory=list)      # original indices of the rows/cols of Q
    levels: list = field(default_factory=list)    # factors grouped by pass; >1 entry = nested (filtration only)

    @property
    def nested(self): return len(self.levels) > 1

def _sparse(M):
    n = len(M); R = [dict() for _ in range(n)]; C = [dict() for _ in range(n)]
    for i in range(n):
        for j, v in enumerate(M[i]):
            v = int(v)
            if v:
                R[i][j] = v; C[j][i] = v
    return R, C

def _delete(R, C, o):
    for k in list(R[o]): C[k].pop(o, None)
    for k in list(C[o]): R[k].pop(o, None)
    R[o] = {}; C[o] = {}

def _vertex_pass(R, C, alive, factors):
    ws = {v for i in alive for j, v in R[i].items() if j != i}
    groups = defaultdict(list)
    for i in alive:
        d = R[i].get(i, 0)
        ro = frozenset((k, v) for k, v in R[i].items() if k != i)
        co = frozenset((k, v) for k, v in C[i].items() if k != i)
        groups[('open', d, ro, co)].append(i)
        for w in ws:
            groups[('closed', w, d, ro | {(i, w)}, co | {(i, w)})].append(i)
    used, changed = set(), False
    for key, mem in groups.items():
        mem = [x for x in mem if x not in used]
        if len(mem) < 2: continue
        w = 0 if key[0] == 'open' else key[1]
        rep, others = mem[0], mem[1:]
        if any(R[rep].get(o, 0) != w or R[o].get(rep, 0) != w for o in others): continue
        r = len(mem); d = R[rep].get(rep, 0)
        factors.append(([[d - w]], r - 1))
        for o in others:
            _delete(R, C, o); alive.discard(o); used.add(o)
        for k in list(R[rep]):
            if k != rep:
                R[rep][k] *= r; C[k][rep] = R[rep][k]
        nd = d + (r - 1) * w
        if nd: R[rep][rep] = nd; C[rep][rep] = nd
        else: R[rep].pop(rep, None); C[rep].pop(rep, None)
        used.add(rep); changed = True
    return changed

def _validate_families(families, n):
    """Structural checks that are always run (independent of check=):
    every block in a family has the same length a >= 1, a family has r >= 2 blocks,
    all indices are in range, and no index occurs twice anywhere (within a block,
    across blocks of a family, or across families). Duplicate or overlapping
    blocks previously passed validation and produced a wrong certificate."""
    seen = {}
    for f, fam in enumerate(families):
        fam = [list(b) for b in fam]
        if len(fam) < 2:
            raise ValueError(f"family {f}: needs at least 2 blocks")
        a = len(fam[0])
        if a < 1 or any(len(b) != a for b in fam):
            raise ValueError(f"family {f}: blocks must be nonempty and of equal length")
        for bi, b in enumerate(fam):
            for v in b:
                if not isinstance(v, int) or isinstance(v, bool) or not 0 <= v < n:
                    raise ValueError(f"family {f}, block {bi}: index {v!r} out of range")
                if v in seen:
                    raise ValueError(f"index {v} used twice (family {seen[v][0]} block {seen[v][1]} and family {f} block {bi}); twin blocks must be pairwise disjoint")
                seen[v] = (f, bi)

def _block_reduce(R, C, alive, factors, families, check=True):
    for fam in families:
        r = len(fam); F0 = fam[0]
        B = [[R[a].get(b, 0) for b in F0] for a in F0]
        if check:
            for blk in fam[1:]:
                if [[R[a].get(b, 0) for b in blk] for a in blk] != B:
                    raise ValueError("twin blocks differ")
                twin_idx = set().union(*map(set, fam))
                for a, a0 in zip(blk, F0):
                    # row (outgoing) couplings S[a, outside] and column (incoming) couplings S[outside, a]
                    out_a = {k: v for k, v in R[a].items() if k not in blk}
                    out_0 = {k: v for k, v in R[a0].items() if k not in F0}
                    in_a = {k: v for k, v in C[a].items() if k not in blk}
                    in_0 = {k: v for k, v in C[a0].items() if k not in F0}
                    if out_a != out_0 or in_a != in_0:
                        raise ValueError("twin couplings differ (row or column)")
                    if any(k in twin_idx for k in out_a) or any(k in twin_idx for k in in_a):
                        raise ValueError("twins are coupled to each other (use W-coupled reduction)")
        factors.append((B, r - 1))
        for blk in fam[1:]:
            for o in blk:
                _delete(R, C, o); alive.discard(o)
        s = set(F0)
        for a in F0:
            for k in list(R[a]):
                if k not in s:
                    R[a][k] *= r; C[k][a] = R[a][k]

def twin_reduce(M, families=None, vertex_twins=True, max_passes=50, check=True):
    """Exact twin reduction of an integer square matrix M (list of lists or numpy array).
    families: optional list of block-twin families (each a list of equally ordered index lists, mutually
    uncoupled, i.e. W = 0; a nonzero W is supported only for scalar vertex twins).
    vertex_twins=True repeats vertex passes on successive quotients: use the result for determinants; for group
    structure see splitting.split_report, which uses one simultaneous level only."""
    M = [list(map(int, row)) for row in M]
    R, C = _sparse(M); alive = set(range(len(M))); factors = []
    if families:
        families = [[[int(v) if hasattr(v, "__index__") and not isinstance(v, bool) else v for v in b] for b in fam] for fam in families]
        _validate_families(families, len(M))
    levels = []
    if families:
        _block_reduce(R, C, alive, factors, families, check=check); levels.append(list(factors))
    if vertex_twins:
        for _ in range(max_passes):
            before = len(factors)
            if not _vertex_pass(R, C, alive, factors): break
            levels.append(factors[before:])
    kept = sorted(alive); pos = {v: i for i, v in enumerate(kept)}
    Q = [[0] * len(kept) for _ in kept]
    for i in kept:
        for j, v in R[i].items():
            Q[pos[i]][pos[j]] = v
    return Reduction(factors, Q, kept, levels)
