import sys, math, random
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')); sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from algebraic_frontend import algebraic_reduce
from eth_frontend import reduce_for_eth
from hard_families import php, rand3, tseitin
def scale(n):
    return 0 if n<=0 else n*math.log(math.log(n+16))**2/math.sqrt(math.log(n+16))
def row(name,n,cnf):
    m,red,f,st=algebraic_reduce(n,cnf)
    if m is None: print(f'{name}: n={n} -> 대수 앞단에서 UNSAT 판정'); return
    parts,_=reduce_for_eth(m,red)
    big=max([s for s,_ in parts] or [0]) if parts is not None else 0
    print(f'{name}: n={n}, SVD랭크={st["spectral_rank"]}, 대수 앞단 후 {m}, ETH앞단 후 최대 성분 {big}, 지수 runtimeScale {scale(n):.0f} -> {scale(big):.0f}')
for n in [100,200,400]: row(f'random 3-SAT 4.26', *rand3(n,4.26,0))
for k in [6,10]: row(f'PHP n={k}', *php(k))
for v in [50,200]: row(f'Tseitin V={v}', *tseitin(v,v))
# 동치가 많은 공식: 체인 x_i <-> x_{i+1} 위에 무작위 3-절
r=random.Random(3); n=200; cnf=[]
for i in range(0,n-1):
    if i%4: cnf += [((i,True),(i+1,False)),((i,False),(i+1,True))]
cnf += [tuple((v,r.random()<.5) for v in r.sample(range(n),3)) for _ in range(150)]
row('동치 체인+3-절', n, cnf)
