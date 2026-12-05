"""Exact lower-bound certificate for the exponential growth rate."""
from pathlib import Path
from sys import argv

n, q = 50, 10**6
file=Path(argv[1]) if len(argv)>1 else Path(__file__).with_name('counts-0-50.txt')
rows=[list(map(int,line.split())) for line in file.read_text().splitlines() if line and line[0]!='#']
assert [i for i,_ in rows]==list(range(n+1))
a=[num for _,num in rows]
b=[0]
for j in range(1,n+1):
    b.append(a[j]-sum(b[i]*a[j-i] for i in range(1,j)))
assert min(b)>=0
def passes(p):
    return sum(b[j]*q**j*p**(n-j) for j in range(1,n+1))>p**n
lo,hi=2*q,3*q
assert passes(lo) and not passes(hi)
while hi-lo>1:
    mid=(lo+hi)//2
    if passes(mid):lo=mid
    else:hi=mid
assert passes(lo) and not passes(lo+1)
print(a[-1], f"L > {lo//q}.{lo%q:06d}", f"exact integer test at {lo}/{q}")
