import argparse, hashlib, json, time
from . import graphs, fibres
from .twinreduce import twin_reduce
from .invariants import det, corank_p, reduction_det
from .splitting import split_report
def main():
    ap = argparse.ArgumentParser(prog="divjac", description="Jacobians of divisibility graphs")
    ap.add_argument("command", choices=["tau", "ranks", "split"])
    ap.add_argument("graph", choices=["divisor", "coprime", "hyperbola", "er", "sierpinski", "gaussian"])
    ap.add_argument("n", type=int)
    ap.add_argument("--primes", default="2,3,5,7,11,13")
    ap.add_argument("--direct", action="store_true", help="skip twin reduction (baseline)")
    a = ap.parse_args()
    M = {"divisor": graphs.divisor, "coprime": graphs.coprime, "hyperbola": graphs.hyperbola, "er": graphs.erdos_renyi,
         "sierpinski": graphs.sierpinski, "gaussian": graphs.gaussian_divisor}[a.graph](a.n)
    fam = fibres.divisor_families(a.n) if a.graph == "divisor" else None
    t = time.time(); out = {"size": len(M)}
    if a.command == "tau":
        if a.direct: out["tau"] = abs(det(M))
        else:
            red = twin_reduce(M, families=fam); out["reduced_size"] = len(red.Q); out["tau"] = abs(reduction_det(red))
        digits = str(out.pop("tau")); out["tau_digits"] = len(digits)
        out["tau_sha256"] = hashlib.sha256(digits.encode()).hexdigest()   # compare with --direct
    elif a.command == "ranks":
        out["ranks"] = {p: corank_p(M, p) for p in map(int, a.primes.split(","))}
    else:
        if fam is None:
            # Revision 6.1: only the divisor graph has a defined twin-family policy (prime fibres, one level).
            # Without families, split_report would compare the group with itself and report a vacuous split.
            raise SystemExit(f"divjac split: not supported for graph '{a.graph}'. The split command is defined only "
                             "for 'divisor', where the twin families are the prime fibres of Theorem 4.2. "
                             "For other graphs call splitting.split_report with explicit families or vertex_twins=True.")
        r = split_report(M, families=fam); out.update({k: r[k] for k in ("split", "gcd")})
        out["families"] = "divisor prime fibres (one simultaneous level)"; out["family_count"] = len(fam)
    out["seconds"] = round(time.time() - t, 3); print(json.dumps(out))
if __name__ == "__main__": main()
