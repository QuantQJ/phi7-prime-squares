"""Exact arithmetic certificate for CANDIDATE_POWER_PROOF.md.

This verifies dimensions, Taylor weights and exponent margins only.
It does not prove the determinant lemma, generic index, or novelty.
"""
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json

delta = F(1, 100000)
w = F(3331, 20000)
u = F(1, 6) + delta/3
v = F(5, 12) - delta/6
C = comb(24, 5)
N = 6*C
R = 5*C
assert (C,N,R) == (42504,255024,212520)

# Integer-weight enumeration; multiplicity counts monomials in five s variables.
limit = 100
jets = sorted((3331*j+20000*k, comb(j+4,4), j, k)
              for j in range(limit+1) for k in range(limit+1))
left = R
weighted_sum = 0
selected = []
for weight, multiplicity, j, k in jets:
    take = min(left,multiplicity)
    weighted_sum += take*weight
    if take:
        selected.append({'s_degree':j,'epsilon_degree':k,'multiplicity_used':take})
    left -= take
    if left == 0:
        largest_weight = weight
        break
assert left == 0
# Every omitted j or k has strictly larger weight than the last selected jet.
assert 3331*(limit+1) > largest_weight
assert 20000*(limit+1) > largest_weight
W = F(weighted_sum,20000)
height_cost = R*(19*u+v)
margin = W-height_cost
assert W == F(3816946891,5000)
assert height_cost == F(3807715527,5000)
assert margin == F(2307841,1250) > 0
assert N-R+1 == C+1

resultant_degree = 4*8 + 2*16*19
eta = F(1,40000)
assert resultant_degree == 640
assert comb(564,5) == 467189912112
assert 19*comb(564,5) == 8876608330128
assert w+5*u+eta == F(39997,40000)
assert w+5*u+eta <= F(19999,20000)
assert w+5*u == F(9999,10000)
assert 6*w == F(9993,10000)
assert w+5*u+2*eta == F(19999,20000)
out = {
    'status':'PASS',
    'scope':'exact arithmetic only; analytic/geometric claims require separate proof',
    'delta':str(delta),'grid_exponent':str(w),
    'alpha_exponent':str(u),'beta_exponent':str(v),
    'coefficient_dimension':C,'monomial_dimension':N,'minor_size':R,
    'minimum_nullity':N-R+1,
    'Taylor_weight_sum':str(W),'denominator_cost':str(height_cost),
    'strict_margin':str(margin),
    'classical_resultant_degree_not_used':resultant_degree,
    'uniform_generation_degree':559,
    'uniform_eliminant_columns':comb(564,5),
    'uniform_eliminant_degree_bound':19*comb(564,5),
    'global_assembly_exponent':str(w+5*u+eta),
    'base_count_exponent':str(w+5*u),
    'small_U_count_exponent':str(6*w),
    'proposed_final_exponent':str(w+5*u+2*eta),
    'selected_jets':selected,
}
Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='selected_jets'},indent=2))
