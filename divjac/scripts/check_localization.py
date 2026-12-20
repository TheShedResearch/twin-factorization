"""Theorem S(c) consistency check: non-split at p  =>  exists class m with p | r_m(n) and p | g_m.
Uses splitting_survey.json (computed before the theorem was formulated; this is a consistency check, not a blind test)."""
import json
from divjac import fibres
from divjac.invariants import det
rows = json.load(open("splitting_survey.json"))
g = {}
viol, n_ns, n_pred, n_pred_split = [], 0, 0, 0
for x in rows:
    n = x["n"]; cls = fibres.prime_classes(n)
    def bad_primes():
        out = set()
        for m, qs in cls.items():
            if m not in g: g[m] = abs(det(fibres.G(m)))
            for p in (2, 3, 5, 7, 11, 13):
                if len(qs) % p == 0 and g[m] % p == 0 and len(qs) >= 2: out.add(p)
        return out
    pred = bad_primes()
    ns = {int(p) for p in x["nonsplit"]}
    for p in ns:
        n_ns += 1
        if p not in pred: viol.append((n, p))
    for p in pred:
        n_pred += 1
        if p not in ns: n_pred_split += 1
print(f"n range {rows[0]['n']}..{rows[-1]['n']}: non-split (n,p) pairs = {n_ns}; violations of S(c) = {len(viol)} {viol[:5]}")
print(f"(n,p) pairs where S(c) permits non-splitting = {n_pred}; of these actually split = {n_pred_split}")
