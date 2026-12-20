for spec in "coprime 2000" "er 2000"; do for m in flint tf; do timeout 1500 python3 bench1.py $spec $m det || echo "{\"spec\":\"$spec\",\"mode\":\"$m\",\"task\":\"det\",\"timeout\":true}"; done; done
timeout 1500 python3 bench1.py divisor 5000 tf det || echo '{"spec":"divisor 5000","mode":"tf","task":"det","timeout":true}'
timeout 1500 python3 bench1.py hyperbola 6000 tf det || echo '{"spec":"hyperbola 6000","mode":"tf","task":"det","timeout":true}'
