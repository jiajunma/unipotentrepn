import CombUnipotent.Orbit.Eigenflag.SinglePair
import CombUnipotent.Orbit.FullLevi

/-! # The exact middle and the long bottoms over a top complex orbit -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}

/-- In the range of (9.35) the equal-height pair is inserted at
the first or the second column, before any ties. -/
theorem top_position (hs : xs.SortedGE) (hk : 0 < k) (h₂ : second xs ≤ k) :
    position xs k = if first xs ≤ k then 0 else 1 := by
  have h := width_iff hs k
  have h₀ : 0 < width xs k ↔ k < first xs := h 0
  have h₁ : 1 < width xs k ↔ k < second xs := h 1
  have hw : position xs k = width xs k := by simp [position,cut,hk.ne']
  rw [hw]
  split <;> omega

omit [FiniteDimensional ℂ V] in
/-- The general paired insertion agrees with the corrected complex
columns, including trailing zero columns. -/
theorem top_columns (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (hc : HasColumns T (induce o k xs)) : HasColumns T (glInduce o xs [k]) :=
  fun i ↦ (hc i).trans (diagram_ranks (glInduce_zero hp hk h₂).symm i)

/-- The pointwise incidence over a top matrix is exactly the flag
space for the open middle orbit. -/
theorem top_middle (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (ht : T ∈ C.g) (hc : HasColumns T (induce o k xs)) :
    admissible C T xs k P ↔ Flag C T xs [k] P :=
  single_pair_exact hp ht (top_columns hp hk h₂ hc)

/-- All bottoms of chains of length at least three lie in every
top flag, including both exceptional cases. -/
theorem bottom_three (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (ht : T ∈ C.g) (hc : HasColumns T (induce o k xs)) (h : admissible C T xs k P) :
    level T 2 ≤ P := by
  obtain ⟨hP,_⟩ := (single_pair_iff hp ht (top_columns hp hk h₂ hc)).mp h
  have he := top_position hp.sorted hk h₂
  exact le_trans (inf_le_inf_left _ (image_pow_le T (by split at he <;> omega))) hP.lower

end BMSZ.Orbit.Eigenflag
