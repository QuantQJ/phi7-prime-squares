import CandidateActualPairData

/-! End-to-end assembly. The only external hypothesis is the fixed-alpha
multiplicity corollary stated explicitly in CandidateActualPairData. -/
namespace CandidateCompletedAssembly
open CandidateActualPairData CandidateConstructBlock CandidateFinalAssembly CandidateTarget
open CandidateArithmeticBlock CandidateBoxEliminantCount
open CandidateCyclotomicPowerBasis CandidateCyclotomicFieldStructure
open Filter Topology
open scoped BigOperators

/-- Actual pairs, chosen arithmetic witnesses, chart subdivision, box geometry,
uniform elimination and finite counting imply the target, conditional only on
the explicitly stated classical fixed-alpha multiplicity input. -/
theorem powerSaving_of_fixedAlphaMultiplicity (hMultiplicity : FixedAlphaMultiplicity) :
    CandidatePowerSaving := by
  classical
  obtain ⟨C0,hC0,S,hS,T,hT,hpoints⟩ := exists_pair_data
  have hη : 0 < (C0 ^ 6)⁻¹ := by positivity
  obtain ⟨C,hC,hblocks⟩ := construct_blocks ((C0^6)⁻¹) S T hη hT
  obtain ⟨Hr,hHr⟩ := Filter.eventually_atTop.mp hblocks
  obtain ⟨CF,hCF,hfibres⟩ := hMultiplicity T hT
  let V : ℝ := 20250000 * (degreeBound 19 : ℝ) * C^5
  have hC0' : 0 ≤ C := by linarith
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hCV : 0 ≤ CF * (36 * V) := by positivity
  refine ⟨CF * (36 * V) + 1, by positivity, max 8 ⌈Hr⌉₊, ?_⟩
  intro H hH
  have hH8 : 8 ≤ H := (le_max_left _ _).trans hH
  have hH1 : 1 ≤ H := by omega
  have hHR1 : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hHR0 : (0 : ℝ) < H := by positivity
  have hHceil : ⌈Hr⌉₊ ≤ H := (le_max_right _ _).trans hH
  have hlarge : Hr ≤ (H : ℝ) := (Nat.le_ceil Hr).trans (by exact_mod_cast hHceil)
  let Q := pairs H
  let w (q : Σ _ : ℕ, ℕ) (hq : q ∈ Q) : PairData C0 S T H q :=
    Classical.choice (hpoints H hH8 q hq)
  let Label := Σ _ : Fin 6 × Fin 6, Fin 6 → ℤ
  let f (q : Σ _ : ℕ, ℕ) : Label :=
    if hq : q ∈ Q then ⟨((w q hq).j, (w q hq).k), (w q hq).a⟩ else ⟨(0,0),0⟩
  have hf (q : Σ _ : ℕ, ℕ) (hq : q ∈ Q) :
      f q = ⟨((w q hq).j, (w q hq).k), (w q hq).a⟩ := dite_eq_left hq
  let A (jk : Fin 6 × Fin 6) : Finset (Fin 6 → ℤ) :=
    (Q.filter fun q => (f q).1 = jk).image fun q => (f q).2
  have hW (jk : Fin 6 × Fin 6) (a : Fin 6 → ℤ) (ha : a ∈ A jk) :
      Nonempty (ChartPoint ((C0^6)⁻¹) S T H jk.1 jk.2 a) := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hq,hjk⟩ := Finset.mem_filter.mp hq
    rw [hf q hq] at hjk ⊢
    have hj : (w q hq).j = jk.1 := congrArg Prod.fst hjk
    have hk : (w q hq).k = jk.2 := congrArg Prod.snd hjk
    exact ⟨by simpa only [hj,hk] using (w q hq).point⟩
  have hAcount (jk : Fin 6 × Fin 6) : ((A jk).card : ℝ) ≤ V * (H : ℝ)^(9999 / 10000 : ℝ) := by
    obtain ⟨B,hBA⟩ := hHr H hlarge jk.1 jk.2 (A jk)
      (fun a ha => Classical.choice (hW jk a ha))
    have hh := B.card_bound zeta_isPrimitiveRoot hHR1 hC
    simpa only [hBA, V] using hh
  let labels : Finset Label := Q.image f
  have hsubset : labels ⊆ Finset.univ.sigma A := by
    intro t ht
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
      Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,rfl⟩,rfl⟩⟩
  have hlabels : (labels.card : ℝ) ≤ (36 * V) * (H : ℝ)^(9999 / 10000 : ℝ) := by
    calc
      (labels.card : ℝ) ≤ ((Finset.univ.sigma A).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsubset
      _ = ∑ jk : Fin 6 × Fin 6, ((A jk).card : ℝ) := by
        simp only [Finset.card_sigma, Nat.cast_sum]
      _ ≤ ∑ _jk : Fin 6 × Fin 6, V * (H : ℝ)^(9999 / 10000 : ℝ) :=
        Finset.sum_le_sum fun jk _ => hAcount jk
      _ = _ := by simp; ring
  obtain ⟨F,hF,hbound⟩ := hfibres H hH8
  have hlabelF (t : Label) (ht : t ∈ labels) :
      ((pairs H).filter fun q => f q = t).card ≤ F := by
    obtain ⟨q,hq,hqt⟩ := Finset.mem_image.mp ht
    have hat : (w q hq).a = t.2 := by
      have hh := congrArg (fun s : Label => s.2) hqt
      simpa only [hf q hq] using hh
    have hrad : ∀ i, |(t.2 i : ℝ)| ≤ T * (H : ℝ)^(50001 / 300000 : ℝ) := by
      rw [← hat]
      exact (w q hq).radial
    apply (Finset.card_le_card (show (pairs H).filter (fun q => f q = t) ⊆
        (pairs H).filter (fun q => Represents t.2 q) from ?_)).trans (hbound t.2 hrad)
    intro r hr
    obtain ⟨hr,hrt⟩ := Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hr,?_⟩
    have har : (w r hr).a = t.2 := by
      have hh := congrArg (fun s : Label => s.2) hrt
      simpa only [hf r hr] using hh
    rw [← har]
    exact (w r hr).representation
  have hcount : (largePrimeCount H : ℝ) ≤ (F : ℝ) * (labels.card : ℝ) := by
    exact_mod_cast count_le_of_labels H labels f
      F (fun q hq => Finset.mem_image_of_mem f hq) hlabelF
  have hpow : (H : ℝ)^(9999 / 10000 + 1 / 40000 : ℝ) ≤
      (H : ℝ)^(1 - 1 / 20000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hHR1 (by norm_num)
  calc
    (largePrimeCount H : ℝ) ≤ (F : ℝ) * (labels.card : ℝ) := hcount
    _ ≤ (CF * (H : ℝ)^(1 / 40000 : ℝ)) *
        ((36 * V) * (H : ℝ)^(9999 / 10000 : ℝ)) :=
      mul_le_mul hF hlabels (by positivity) (by positivity)
    _ = (CF * (36 * V)) * (H : ℝ)^(9999 / 10000 + 1 / 40000 : ℝ) := by
      rw [Real.rpow_add hHR0]; ring
    _ ≤ (CF * (36 * V)) * (H : ℝ)^(1 - 1 / 20000 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow hCV
    _ ≤ (CF * (36 * V) + 1) * (H : ℝ)^(1 - 1 / 20000 : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

#print axioms powerSaving_of_fixedAlphaMultiplicity
end CandidateCompletedAssembly
