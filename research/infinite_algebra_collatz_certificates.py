"""Symbolic Collatz descent certificates for whole infinite residue classes.

For accelerated T(n)=n//2 if even, (3*n+1)//2 if odd,
on n = r + 2**k*m the first k parity branches are fixed.
After j <= k steps T^j(n)=(a*n+b)/2**j. Inductively,
even: (a,b,d)->(a,b,2*d); odd: ->(3*a,3*b+d,2*d).
Parity is determined by r because d divides 2**k and j<k.
If a<d and (d-a)*least_n>b then T^j(n)<n for every
n in that class with n>1. Each accelerated step is one or two
ordinary Collatz steps. This is a symbolic class certificate,
not a test of finitely many individual starting integers.

Limitation: n=2**r-1 has T^j(n)=3**j*2**(r-j)-1 for j<=r,
so no uniform finite step bound proves strict descent for all n.
Uncertified classes remain open; no full conjecture proof claimed.
"""
def certificate(r,k):
    least = r if r > 1 else r + (1<<k)
    a,b,d = 1,0,1
    for j in range(1,k+1):
        if ((a*r+b)//d)%2:
            a,b = 3*a,3*b+d
        d *= 2
        if a < d and (d-a)*least > b:
            return j,a,b,d
    return None

def coverage(k):
    total = 1<<(k-1)
    proved = sum(certificate(r,k) is not None for r in range(1,1<<k,2))
    return proved,total

if __name__ == "__main__":
    for k in (4,8,12,16,20):
        p,t=coverage(k)
        print(k,p,t,t-p,100*p/t)
