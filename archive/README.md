# Divisor-graph sandpile investigation — code & data bundle (2026-12-06)
records/  frozen conjecture (+sha256), post-freeze hypotheses (+sha256; validation outcome and H4 appended after)
code/     exp1.py (exact SNF, n<=24) | exp2.py (p-ranks, python) | rankp.c (fast mod-p corank, C) | analyze.py, bound.py,
          gadget.py, refined.py, fin*.py (pre-freeze analysis) | nest.py (A_m^(c), nested-twin lemma checks) |
          thm3.py (eventual divisibility) | sigma.py (sigma_p(n)) | anom.py (core-projection of kernels) |
          p1corr.py (P1 correction) | p3.py, p3vec.py (p=3 structures) | general.py, coprime2.py (coprime/hyperbola graphs) |
          validate.py (validation analysis) | h4.py (H4 test) | rk.py, nsp.py, kern.py (mod-p linear algebra)
data/     ranks_*.json, r1113_*.json (pre-freeze ranks) | outA/outB.txt (raw validation ranks: n then corank for
          p=2,3,5,7,11,13,17,19,23,29,31) | validation_results.json (ranks + delta) | sample_n.txt | h4_711.txt | gen_coprime.txt
Rebuild C: gcc -O3 -o rankp rankp.c ; ./rankp <n> <p1> <p2> ...
Note: some scripts import each other and print side output on import; paths assume the original layout (/home/claude, /home/claude/v).

## Part II additions
records/PART2_FROZEN.md (+ PART2.sha256: two hashes, before PII-1/2 and before PII-4; outcomes appended)
code/grank.c (generic mod-p corank of a binary int32 matrix) | ff.py, ffbound.py, ffkern.py, ffk2.py, ffsym.py
(function-field divisor graphs) | gauss.py, gbound.py (Gaussian-ideal divisor graph) | sg.py, sgdet.py (Sierpinski)
| lemma_t.py (Lemma R check on random posets; t=3 iterated twin family)

## Part III additions
records/PART3_FROZEN.md (+ PART3.sha256: successive hashes, each before the corresponding computation; outcomes appended)
code/tf.py (twin factorization identity + residual factoring) | gdet.c (det mod p) | fftau.py, v13.py (exact spanning-tree
counts of polynomial divisor graphs via CRT; large-prime exponent law) | ffg.py (fibre block determinants over F_2) |
resid.py (residual Jacobian Q_n) | h7.py | p11.py | cstar.py (out-of-sample C* test)
data/cstar_output.txt

## Part IV additions
records/PART4_FROZEN.md (+ PART4.sha256)
code/twinreduce.py (general TwinReduce algorithm, theorem T-F') | graphs.py (test families) | bench1.py, grid.sh, grid2.sh
(FLINT vs TwinReduce benchmarks; requires pip install python-flint) | split.py (extension splitting test via FLINT snf)
data/grid.jsonl, grid2.jsonl (raw benchmark records; grid.jsonl includes one traceback line from the disclosed digit-limit bug)
