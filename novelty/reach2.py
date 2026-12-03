# Finer scan: also allow w above the minimal admissible value; report the smallest eta with exponent < 1 for (d,k)=(6,2).
from math import comb
def best(d,k,eta):
    b=d-k*eta
    c=[0]+[comb(d,j)*comb(d-2,j-1)*k**(j-1) for j in range(1,d)]
    H=lambda t: sum(c[j]*t**j for j in range(1,d))
    Ha=lambda t: sum(c[j]*(d-j)*t**j for j in range(1,d))/d
    Hb=lambda t: sum(c[j]*j*t**(j-1) for j in range(1,d))/d
    wmin=min(max((((d+1)*(eta+b*t)/d**2)**d/H(t))**(1/(d-1)),(((eta+b*t)/(d-1))**(d-1)/min(Ha(t),Hb(t)))**(1/(d-2))) for t in [i/1000 for i in range(1,60000)])
    out=None
    for s in range(0,400):
        m=(d-1)*wmin+s*0.0025
        if m>=min(eta,b): break
        U=(eta-m)/d; V=(b-m)/d
        psi=lambda h,Dd:(U**h*V**h/((k*U+V)**(h-1)*Dd))**(1/h)
        dl={d:psi(d,U+V),1:max(U/2,min(U,V/((d-1)*(k-1))))}
        for h in range(2,d): dl[h]=psi(h,min(U,V))
        tot=m+sum(max(dl[x] for x in range(h,d+1)) for h in range(1,d+1))
        if out is None or tot<out[0]: out=(tot,m,(d-1)*wmin,V/U)
    return out
for e in [2.49999,2.5,2.51,2.52,2.525,2.53,2.54,2.6,2.65,2.7]:
    r=best(6,2,e); print("eta=%.5f exponent=%.4f m=%.4f (min m %.4f) V/U=%.3f"%(e,r[0],r[1],r[2],r[3]))
