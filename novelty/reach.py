# Evaluate the exponent formulas of the OpenAI manuscript (eqs 5.1, 5.2/10.4, 10.3, 11.2)
# for general (d,k), at a single eta (interval width ignored, tau=0).
from math import comb
import sys
def run(d,k,eta,verbose=False):
    b=d-k*eta
    if b<=0: return None
    c=[0]+[comb(d,j)*comb(d-2,j-1)*k**(j-1) for j in range(1,d)]
    H=lambda t: sum(c[j]*t**j for j in range(1,d))
    Ha=lambda t: sum(c[j]*(d-j)*t**j for j in range(1,d))/d
    Hb=lambda t: sum(c[j]*j*t**(j-1) for j in range(1,d))/d
    best=None
    for i in range(1,4000):
        t=i/200.0
        w1=(((d+1)*(eta+b*t)/d**2)**d/H(t))**(1/(d-1))
        w2=(((eta+b*t)/(d-1))**(d-1)/min(Ha(t),Hb(t)))**(1/(d-2))
        w=max(w1,w2); m=(d-1)*w
        if m>=min(eta,b): continue
        U=(eta-m)/d; V=(b-m)/d
        psi=lambda h,Dd:(U**h*V**h/((k*U+V)**(h-1)*Dd))**(1/h)
        g=(d-1)*(k-1)
        dl={d:psi(d,U+V),1:max(U/2,min(U,V/g))}
        for h in range(2,d): dl[h]=psi(h,min(U,V))
        E=sum(max(dl[s] for s in range(h,d+1)) for h in range(1,d+1))
        tot=m+E
        if best is None or tot<best[0]: best=(tot,t,w,m,U,V,V/U)
    return best
if __name__=="__main__":
    for (d,k,etas) in [(6,4,[1.0,1.1,1.18]),(4,2,[1.0,1.3,1.6]),(6,2,[2.0,2.2,2.3,2.4,2.45,2.5,2.55,2.6,2.7,2.8,2.9])]:
        for e in etas:
            r=run(d,k,e)
            print(d,k,"eta=%.3f"%e, "no admissible cut" if r is None else "exponent=%.4f t*=%.2f m=%.4f U=%.4f V=%.4f V/U=%.3f"%(r[0],r[1],r[3],r[4],r[5],r[6]))
