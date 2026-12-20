from nest import A, classes
from rk import rank_p
# Claim: 3 | g_m for all m>=11 ; find for p=5,7,11 the last m<=260 with p not dividing g_m
for p in (3,5,7,11,13):
    bad=[m for m in range(1,261) if rank_p(A(m,1),p)==m]
    print(p,'m<=260 with p NOT dividing g_m: count',len(bad),' last few',bad[-6:])
# p=2: search small a, odd c, for even det A_a^(c)
for c in (1,3,7,15):
    ev=[a for a in range(1,40) if rank_p(A(a,c),2)<a]
    print('c',c,'a<40 with det A_a^(c) even:',ev[:12])
