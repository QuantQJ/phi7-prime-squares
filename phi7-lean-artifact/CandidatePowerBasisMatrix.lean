import CandidateCyclotomicChartFormulas
import Mathlib.RingTheory.Norm.Defs

/-! The companion matrix is actual multiplication in any six-dimensional
power basis satisfying the seventh-cyclotomic relation. Norm and arithmetic
coordinate equations follow from the standard algebra multiplication map. -/
namespace CandidatePowerBasisMatrix

open Module Matrix CandidateCyclotomicChartFormulas
open scoped BigOperators

variable {R K : Type*} [CommRing R] [CommRing K] [Algebra R K]

/-- Multiplication by the power-basis generator is the explicit companion. -/
theorem leftMulMatrix_generator
    (b : Basis (Fin 6) R K) (ζ : K)
    (hb : ∀ i : Fin 6, b i = ζ ^ i.val)
    (hroot : ζ ^ 6 = -∑ i : Fin 6, ζ ^ i.val) :
    Algebra.leftMulMatrix b ζ = companion (R := R) := by
  have hcol : ∀ j : Fin 6, ζ * b j = ∑ i : Fin 6, (companion (R := R)) i j • b i := by
    intro j
    fin_cases j <;> norm_num [companion, hb, Fin.sum_univ_succ]
    all_goals ring_nf
    norm_num [Fin.sum_univ_succ] at hroot
    linear_combination hroot
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul, hcol]
  simp [Finsupp.single_apply, eq_comm]

/-- The complete multiplication matrix in the same power basis. -/
theorem leftMulMatrix_coordinates
    (b : Basis (Fin 6) R K) (ζ : K)
    (hb : ∀ i : Fin 6, b i = ζ ^ i.val)
    (hroot : ζ ^ 6 = -∑ i : Fin 6, ζ ^ i.val) (β : K) :
    Algebra.leftMulMatrix b β =
      ∑ i : Fin 6, b.repr β i • (companion (R := R)) ^ i.val := by
  conv_lhs => rw [← b.sum_repr β]
  simp only [map_sum, map_smul, hb, map_pow,
    leftMulMatrix_generator b ζ hb hroot]

/-- The field/algebra norm is exactly the determinant of the coordinate matrix. -/
theorem norm_eq_companion_det
    (b : Basis (Fin 6) R K) (ζ : K)
    (hb : ∀ i : Fin 6, b i = ζ ^ i.val)
    (hroot : ζ ^ 6 = -∑ i : Fin 6, ζ ^ i.val) (β : K) :
    Algebra.norm R β =
      (∑ i : Fin 6, b.repr β i • (companion (R := R)) ^ i.val).det := by
  rw [Algebra.norm_eq_matrix_det b, leftMulMatrix_coordinates b ζ hb hroot]

/-- The first power-basis coordinate vector represents one. -/
theorem repr_one
    (b : Basis (Fin 6) R K) (ζ : K)
    (hb : ∀ i : Fin 6, b i = ζ ^ i.val) :
    (fun i => b.repr (1 : K) i) = basisVector (R := R) 0 := by
  have hb0 : b 0 = 1 := by simpa using hb 0
  rw [← hb0]
  ext i
  simp [basisVector, Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- The second power-basis coordinate vector represents the generator. -/
theorem repr_generator
    (b : Basis (Fin 6) R K) (ζ : K)
    (hb : ∀ i : Fin 6, b i = ζ ^ i.val) :
    (fun i => b.repr ζ i) = basisVector (R := R) 1 := by
  have hb1 : b 1 = ζ := by simpa using hb 1
  rw [← hb1]
  ext i
  simp [basisVector, Pi.single_apply, Finsupp.single_apply, eq_comm]

/-- An actual algebra equation gives the arithmetic multiplication-matrix
coordinate equation; the latter is not assumed separately. -/
theorem arithmetic_matrix_equation
    (b : Basis (Fin 6) R K) (ζ : K)
    (hb : ∀ i : Fin 6, b i = ζ ^ i.val)
    (hroot : ζ ^ 6 = -∑ i : Fin 6, ζ ^ i.val)
    (α β : K) (x : R) (h : β ^ 2 * α = algebraMap R K x - ζ) :
    let M := ∑ i : Fin 6, b.repr β i • (companion (R := R)) ^ i.val
    (M * M) *ᵥ (fun i => b.repr α i) = x • basisVector 0 - basisVector 1 := by
  dsimp only
  rw [← leftMulMatrix_coordinates b ζ hb hroot, ← map_mul,
    Algebra.leftMulMatrix_mulVec_repr]
  have heq : β * β * α = algebraMap R K x - ζ := by simpa [pow_two] using h
  rw [heq]
  have hx : algebraMap R K x = x • (1 : K) := by simp [Algebra.smul_def]
  rw [hx]
  ext i
  simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [congrFun (repr_one b ζ hb) i, congrFun (repr_generator b ζ hb) i]

#print axioms leftMulMatrix_generator
#print axioms leftMulMatrix_coordinates
#print axioms norm_eq_companion_det
#print axioms repr_one
#print axioms repr_generator
#print axioms arithmetic_matrix_equation

end CandidatePowerBasisMatrix
