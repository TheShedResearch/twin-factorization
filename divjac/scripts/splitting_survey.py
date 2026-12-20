"""Splitting survey for composite n in [10, N]: 0 -> (+)coker(G_m)^(r_m-1) -> K(D_n) -> R_n -> 0."""
import sys, json
from math import isqrt
from collections import Counter
from divjac import graphs, fibres
from divjac.splitting import split_report
N = int(sys.argv[1]) if len(sys.argv) > 1 else 250
rows = []
for n in range(10, N + 1):
    if all(n % t for t in range(2, isqrt(n) + 1)): continue
    r = split_report(graphs.divisor(n), families=fibres.divisor_families(n))
    rows.append({"n": n, "split": r["split"], "gcd": str(r["gcd"]), "nonsplit": {str(k): v for k, v in r["nonsplit"].items()}})
json.dump(rows, open("splitting_survey.json", "w"), indent=0)
tot = len(rows); g1 = [x for x in rows if x["gcd"] == "1"]; ns = [x for x in rows if not x["split"]]
print(f"composite n in [10,{N}]: {tot}; gcd=1: {len(g1)} (all split: {all(x['split'] for x in g1)}); gcd>1: {tot-len(g1)}; non-split: {len(ns)}")
print("non-split at primes:", Counter(p for x in ns for p in x["nonsplit"]))
for x in ns: print(" n =", x["n"], {p: (v["Sub"], v["R"], "->", v["K"]) for p, v in x["nonsplit"].items()})
