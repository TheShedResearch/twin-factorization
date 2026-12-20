"""Portable. Re-runs the archived seed-3 generator of 400 random instances (FLINT) and counts non-isomorphic
coker S vs coker(B-W)^(r-1) (+) coker Q by population. Zero Smith entries (free rank) are kept."""
import pathlib, sys
root = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root / "divjac"))
import flint
def det(M): return int(flint.fmpz_mat(M).det()) if len(M) else 1
def full_diag(M):
    S = flint.fmpz_mat(M).snf(); return sorted(abs(int(S[i, i])) for i in range(S.nrows()))
src = (root / "archive/rev3_additions/block_compression/check_block_compression.py").read_text()
src = src.replace("sys.path.insert(0,'/home/claude/research_package/divjac')", "pass")
C = dict(q=0, q_ns=0, q_d0=0, q_d0_ns=0, both=0, both_ns=0, comp_bad=0)
def tally(S, BW, Q, K, r, differ):
    if full_diag(S) != full_diag(bd(*([BW] * (r - 2)), K)): C["comp_bad"] += 1
    if det(Q) == 0: return
    C["q"] += 1; C["q_ns"] += differ
    k = "q_d0" if det(BW) == 0 else "both"
    C[k] += 1; C[k + "_ns"] += differ
src = src.replace("if full!=lhs: strict+=1", "if full!=lhs: strict+=1\n    tally(S,BW,Q,K,r,full!=lhs)")
assert "tally(" in src
exec(src)
print(C)
print("infinite example [[1,1],[1,1]]: coker S diag", full_diag([[1,1],[1,1]]), " Q=[2], D=[0]")
