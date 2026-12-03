#!/usr/bin/env python3
"""Independent integer-threshold enumeration; no large determinant materialization."""
from math import comb
from fractions import Fraction as Q
import json

C=comb(24,5); N=6*C; R=5*C
ws,we=3331,20000
# A total scaled weight <=T contains exactly this many six-variable jets.
def cumulative(T):
    if T<0:return 0
    return sum(comb((T-we*l)//ws+5,5) for l in range(T//we+1))
lo,hi=-1,1
while cumulative(hi)<R:hi*=2
while hi-lo>1:
    mid=(lo+hi)//2
    if cumulative(mid)>=R:hi=mid
    else:lo=mid
T=hi
count=S=E=0
terms=[]
for l in range(T//we+1):
    for k in range((T-we*l)//ws+1):
        weight=ws*k+we*l
        if weight<T:
            c=comb(k+4,4);count+=c;S+=k*c;E+=l*c
            terms.append([k,l,c,weight])
remaining=R-count
boundary=[(k,l,comb(k+4,4)) for l in range(T//we+1)
          for k in range((T-we*l)//ws+1) if ws*k+we*l==T]
assert sum(c for k,l,c in boundary)>=remaining
# All boundary choices have identical total weight.
W=Q(ws*S+we*E+remaining*T,20000)
delta=Q(1,100000); u=Q(1,6)+delta/3;v=Q(5,12)-delta/6;w=Q(ws,20000)
den=R*(19*u+v);margin=W-den
assert (C,N,R)==(42504,255024,212520)
assert W==Q(3816946891,5000)
assert margin==Q(2307841,1250)>0
assert N-R+1>C
assert w+5*u==Q(9999,10000)
assert 6*w==Q(9993,10000)
assert Q(9999,10000)+Q(1,40000)+Q(1,40000)==Q(19999,20000)
result={'status':'PASS: exact arithmetic only; analytic and algebraic proofs audited separately',
'C':C,'N':N,'R':R,'nullity_lower_bound':N-R+1,'scaled_weight_cutoff':T,
'jets_strictly_below_cutoff':count,'jets_taken_at_cutoff':remaining,'cutoff_classes':boundary,
'sum_weights':str(W),'denominator_exponent':str(den),'margin':str(margin),
'large_U_cone_exponent':str(w+5*u),'small_U_cone_exponent':str(6*w),
'historical_exponent_including_two_slacks':str(Q(19999,20000)),
'global_assembly_exponent':str(w+5*u+Q(1,40000)),
'final_target_exponent':str(Q(19999,20000))}
print(json.dumps(result,indent=2))
with open('candidate_det_check.json','w') as f:json.dump(result,f,indent=2)
