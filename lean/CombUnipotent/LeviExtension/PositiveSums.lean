import CombUnipotent.LeviExtension.OrbitWeight

/-! # Positive tests for a family of real forms -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen BMSZ.Orbit BMSZ.Orbit.SYD
open scoped Classical

variable {I : Type} (S : Finset I) (a b : I → SYD.Cycle)
variable {W : Type} [CommRing W] [LinearOrder W] [IsStrictOrderedRing W]

/-- A single weighted comparison of the two sums recovers all weak
classes. The labels within a summand require no disjointness. -/
theorem positive_sums (w : SYD.Point → W) (hw : ∀ p, 0 < w p)
    (h : ∀ i ∈ S, a i ≤ b i)
    (e : orbit_weight w (∑ i ∈ S, b i) ≤ orbit_weight w (∑ i ∈ S, a i)) :
    ∀ i ∈ S, a i = b i :=
  (Finset.sum_eq_sum_iff_of_le h).mp
    (positive_total w (fun p _ ↦ hw p) (Finset.sum_le_sum h) e)

/-- The weights may also vary with the real form and the determinant
choice. Positivity on the places where the two classes differ suffices. -/
theorem weighted_terms (w : I → SYD.Point → W)
    (hw : ∀ i ∈ S, ∀ p ∈ (b i - a i).support, 0 < w i p)
    (h : ∀ i ∈ S, a i ≤ b i)
    (e : (∑ i ∈ S, orbit_weight (w i) (b i)) ≤
      ∑ i ∈ S, orbit_weight (w i) (a i)) : ∀ i ∈ S, a i = b i := by
  have h' (i) (hi : i ∈ S) : orbit_weight (w i) (a i) ≤ orbit_weight (w i) (b i) := by
    by_cases he : a i = b i
    · exact le_of_eq (congrArg _ he)
    have hp := weight_detects (w i) (sub_nonneg.mpr (h i hi))
      (sub_ne_zero.mpr (Ne.symm he)) (hw i hi)
    rw [map_sub,sub_pos] at hp
    exact hp.le
  have k := (Finset.sum_eq_sum_iff_of_le h').mp (le_antisymm (Finset.sum_le_sum h') e)
  exact fun i hi ↦ positive_total (w i) (hw i hi) (h i hi) (k i hi).ge

/-- For effective summands it is enough to check strict positivity
on the predicted support, a finite set known in advance. -/
theorem weighted_effective (w : I → SYD.Point → W)
    (hw : ∀ i ∈ S, ∀ p ∈ (b i).support, 0 < w i p)
    (ha : ∀ i ∈ S, 0 ≤ a i) (h : ∀ i ∈ S, a i ≤ b i)
    (e : (∑ i ∈ S, orbit_weight (w i) (b i)) ≤
      ∑ i ∈ S, orbit_weight (w i) (a i)) : ∀ i ∈ S, a i = b i := by
  refine weighted_terms S a b w (fun i hi p hp ↦ hw i hi p ?_) h e
  apply Finsupp.mem_support_iff.mpr
  have h₁ : 0 ≤ a i p := ha i hi p
  have h₂ : a i p ≤ b i p := h i hi p
  have h₃ := Finsupp.mem_support_iff.mp hp
  rw [sub_apply] at h₃
  omega

end BMSZ.Theory.LeviExtension
