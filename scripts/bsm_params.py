"""Check the exact BSM parameter condition (2m-1)^{mk} 2^{s+2mt} <= C(N,k)^m
from PSIC.Hypercontractivity.advantage_le_of_params, in log2 arithmetic."""
from math import comb, log2
def ok(N,s,k,t,m): # (2m-1)^{mk} 2^{s+2mt} <= C(N,k)^m, in log2
    return m*k*log2(2*m-1) + s + 2*m*t <= m*log2(comb(N,k))
def best(N,s,k,t,M=400):
    return [m for m in range(1,M) if ok(N,s,k,t,m)][:1]
t=128
for N,s,k in [(120,6,110),(20000,1000,110),(100000,5000,110)]:
    print(N,s,k,"m found:",best(N,s,k,t),"m=2 ok:",ok(N,s,k,t,2),"log2 C:",round(log2(comb(N,k)),1))
print("lower bound 1/C(120,110) = 2^-%.2f"%log2(comb(120,110)))
# minimal k for gamma=0.05, t=128
for N in [10**4,10**5,10**6,10**7]:
    s=N//20
    for k in range(1,5000):
        if k<=N and best(N,s,k,t,M=2000): print("N=%d s=%d min k=%d m=%s"%(N,s,k,best(N,s,k,t,M=2000))); break
