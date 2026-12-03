import CandidateBoxAssignment
import CandidateWeightedDeterminant

/-! Choose admissible centers from occupied boxes and derive the exact weighted
point-displacement hypothesis used by CandidateMinorVanishing.box_rows. -/
namespace CandidateOccupiedBoxes
open CandidateBoxAssignment CandidateWeightedDeterminant

noncomputable def resolution (H : ℝ) : ℕ := ⌈H ^ (3331 / 20000 : ℝ)⌉₊
noncomputable def label (H : ℝ) (y : Fin 6 → ℝ) : Fin 5 → ℤ :=
  boxIndex (resolution H) (fun i => y i.succ)
noncomputable def zeroCenter (y : Fin 6 → ℝ) : Fin 6 → ℝ := Function.update y 0 0

/-- Rounding the resolution upward makes the actual box width no larger than
H to the negative beta-coordinate weight. -/
theorem resolution_width (H : ℝ) (hH : 0 < H) :
    0 < resolution H ∧ 1 / (resolution H : ℝ) ≤ H ^ (-(3331 / 20000 : ℝ)) := by
  have hS : 0 < H ^ (3331 / 20000 : ℝ) := Real.rpow_pos_of_pos hH _
  have hceil : H ^ (3331 / 20000 : ℝ) ≤ (resolution H : ℝ) := Nat.le_ceil _
  have hM : 0 < resolution H := by
    exact_mod_cast hS.trans_le hceil
  refine ⟨hM, ?_⟩
  calc
    1 / (resolution H : ℝ) ≤ 1 / H ^ (3331 / 20000 : ℝ) :=
      one_div_le_one_div_of_le hS hceil
    _ = _ := by rw [Real.rpow_neg hH.le, one_div]

/-- The exact weighted displacement of two points in the same beta box, measured
from the epsilon-zero center of the second point. -/
theorem same_label_weighted_displacement (H : ℝ) (hH : 0 < H)
    (y z : Fin 6 → ℝ) (hε : |y 0| ≤ 1 / H) (hlabel : label H y = label H z) :
    ∀ v : Fin 6, |(y - zeroCenter z) v| ≤ H ^ (-coordinateWeight v) := by
  obtain ⟨hM, hwidth⟩ := resolution_width H hH
  intro v
  refine Fin.cases ?_ (fun i => ?_) v
  · simpa [zeroCenter, coordinateWeight, Real.rpow_neg_one] using hε
  · have h := (same_box_distance (resolution H) hM
        (fun i => y i.succ) (fun i => z i.succ) hlabel i).le.trans hwidth
    simpa [zeroCenter, coordinateWeight, Fin.succ_ne_zero] using h

/-- A finite family receives explicit box labels and admissible centers chosen from
its own points. In particular the center is not assumed to be a lower grid corner. -/
theorem occupied_weighted_boxes {ι : Type} [DecidableEq ι]
    (T : Finset ι) (point : ι → Fin 6 → ℝ) (H : ℝ) (hH : 0 < H)
    (E : Set (Fin 6 → ℝ))
    (hDir : ∀ t ∈ T, ∀ i : Fin 5, |point t i.succ| ≤ 1)
    (hε : ∀ t ∈ T, |point t 0| ≤ 1 / H)
    (hCenter : ∀ t ∈ T, zeroCenter (point t) ∈ E) :
    ∃ (B : Finset (Fin 5 → ℤ)) (center : (Fin 5 → ℤ) → Fin 6 → ℝ),
      B.card ≤ (2 * resolution H + 1)^5 ∧
      (∀ t ∈ T, label H (point t) ∈ B) ∧
      (∀ b ∈ B, center b ∈ E) ∧
      (∀ t ∈ T, ∀ v, |(point t - center (label H (point t))) v| ≤ H ^ (-coordinateWeight v)) ∧
      (∀ t ∈ T, center (label H (point t)) + (point t - center (label H (point t))) = point t) := by
  classical
  let B := T.image (fun t => label H (point t))
  have hbsub : B ⊆ boxLabels (resolution H) := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
    exact boxIndex_mem _ _ (hDir t ht)
  have hex : ∀ b : Fin 5 → ℤ, ∃ c : Fin 6 → ℝ,
      (b ∈ B → c ∈ E) ∧
      (∀ t ∈ T, label H (point t) = b → ∀ v,
        |(point t - c) v| ≤ H ^ (-coordinateWeight v)) := by
    intro b
    by_cases hb : b ∈ B
    · obtain ⟨t₀, ht₀, hlabel₀⟩ := Finset.mem_image.mp hb
      refine ⟨zeroCenter (point t₀), fun _ => hCenter t₀ ht₀, ?_⟩
      intro t ht hlabel
      exact same_label_weighted_displacement H hH (point t) (point t₀) (hε t ht)
        (hlabel.trans hlabel₀.symm)
    · refine ⟨0, fun h => (hb h).elim, ?_⟩
      intro t ht heq
      exact (hb (heq ▸ Finset.mem_image_of_mem (fun t => label H (point t)) ht)).elim
  choose center hcenter hpoint using hex
  refine ⟨B, center, ?_, ?_, hcenter, ?_, ?_⟩
  · exact (Finset.card_le_card hbsub).trans (le_of_eq (card_boxLabels _))
  · intro t ht
    exact Finset.mem_image_of_mem _ ht
  · intro t ht
    exact hpoint _ t ht rfl
  · intro t ht
    exact add_sub_cancel _ _

#print axioms resolution_width
#print axioms same_label_weighted_displacement
#print axioms occupied_weighted_boxes
end CandidateOccupiedBoxes
