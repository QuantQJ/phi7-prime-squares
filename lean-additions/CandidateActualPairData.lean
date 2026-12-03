import CandidateConstructBlock
import CandidateFinalAssembly

namespace CandidateActualPairData
open CandidateConstructBlock CandidateCountingChartPoint CandidateFinalAssembly CandidateTarget
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldReduction
open CandidateCyclotomicChartFormulas CandidateCyclotomicChartInstantiation
open scoped BigOperators

/-- The actual integral factorization attached to a prime pair. -/
def Represents (a : Fin 6 → ℤ) (q : Σ _ : ℕ, ℕ) : Prop :=
  ∃ b : Fin 6 → ℤ,
    (q.1 : K) - zeta = (∑ i : Fin 6, (a i : K) * zeta ^ (i : ℕ)) *
      (∑ i : Fin 6, (b i : K) * zeta ^ (i : ℕ))^2 ∧
    |(Algebra.norm ℚ (∑ i : Fin 6, (b i : K) * zeta ^ (i : ℕ)) : ℝ)| = (q.2 : ℝ)

structure PairData (C S T H : ℝ) (q : Σ _ : ℕ, ℕ) where
  a : Fin 6 → ℤ
  j : Fin 6
  k : Fin 6
  point : ChartPoint ((C^6)⁻¹) S T H j k a
  representation : Represents a q
  radial : ∀ i, |(a i : ℝ)| ≤ T * H^(50001 / 300000 : ℝ)

/-- All geometric/arithmetic data are supplied by actual prime-square pairs. -/
theorem exists_pair_data :
    ∃ C : ℝ, 0 < C ∧ ∃ S : ℝ, 0 < S ∧ ∃ T : ℝ, 0 < T ∧
    ∀ H : ℕ, 8 ≤ H → ∀ q ∈ pairs H, Nonempty (PairData C S T H q) := by
  obtain ⟨C,hC,S,hS,T,hT,hpoint⟩ := exists_counting_chart_point
  refine ⟨C,hC,S,hS,T,hT,?_⟩
  intro H hH q hq
  obtain ⟨⟨hxl,hxu⟩,hp,hlarge,hdiv⟩ := (mem_pairs H q).mp hq
  let : Fact (Nat.Prime q.2) := ⟨hp⟩
  have hHR : (8 : ℝ) ≤ H := by exact_mod_cast hH
  have hxlR : (H : ℝ) < (q.1 : ℤ) := by exact_mod_cast hxl
  have hxuR : ((q.1 : ℤ) : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast hxu
  have hpH : (H : ℝ) ^ (249999 / 100000 : ℝ) ≤ (q.2 : ℝ) := by
    convert hlarge.le using 1; norm_num
  have hd : (q.2 : ℤ)^2 ∣ (Polynomial.cyclotomic 7 ℤ).eval (q.1 : ℤ) := by
    rw [← phiSeven_eq_cyclotomic_eval]
    exact_mod_cast hdiv
  obtain ⟨a,b,j,k,z,hf,hn,hb,ha,hmax,hz,hr,_,he,hbeta,hsize⟩ :=
    hpoint H hHR q.2 (q.1 : ℤ) hxlR hxuR hpH hd
  refine ⟨{
    a := a
    j := j
    k := k
    point := {
      b := b
      x := (q.1 : ℤ)
      z := z
      hx := hxlR.le
      region := hr
      epsilon := hz
      hb := hb
      ha := ha
      maximal := hmax
      equation := he
      beta := hbeta
      size := (hsize k).1
      radial := (hsize k).2
      factor := ?_
    }
    representation := ?_
    radial := fun i => (hsize i).2
  }⟩
  · simpa only [map_intCast] using hf.symm
  · exact ⟨b, by simpa only [Int.cast_natCast] using hf, hn⟩

/-- Explicit classical input: the uniform fixed-alpha multiplicity corollary of
Evertse--Silverman. This is an assumption, not an axiom or a proved Lean theorem.
It counts only actual prime pairs admitting the indicated integral factorization. -/
def FixedAlphaMultiplicity : Prop := by
  classical
  exact ∀ T : ℝ, 0 < T → ∃ CF : ℝ, 0 < CF ∧ ∀ H : ℕ, 8 ≤ H →
    ∃ F : ℕ, (F : ℝ) ≤ CF * (H : ℝ)^(1 / 40000 : ℝ) ∧
      ∀ a : Fin 6 → ℤ, (∀ i, |(a i : ℝ)| ≤ T * (H : ℝ)^(50001 / 300000 : ℝ)) →
        ((pairs H).filter fun q => Represents a q).card ≤ F

#print axioms exists_pair_data
end CandidateActualPairData
