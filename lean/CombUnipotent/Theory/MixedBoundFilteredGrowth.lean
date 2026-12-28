import CombUnipotent.Theory.MixedBoundFilteredAscending

/-! # It suffices to bound the fixed generator filtration -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical

variable {R : Type} [Ring R] [Algebra ℂ R]
variable (B : Filtered R)


theorem contains {W : Submodule ℂ R} (hw : W.FG) :
    ∃ j : ℕ, W ≤ B.V ^ j := by
  obtain ⟨s,rfl⟩ := hw
  choose j hj using exhaustive B
  refine ⟨s.sup j,Submodule.span_le.mpr ?_⟩
  intro x hx
  exact pow_le_pow_right₀ B.unit (Finset.le_sup (f := j) hx) (hj x)

theorem growth_iff (I : TwoSidedIdeal R) (d : ℕ) :
    Growth I d ↔ ∃ C : ℕ, ∀ n, size I B.V n ≤ C * (n+1)^d := by
  refine ⟨fun h ↦ h _ B.fg B.unit,?_⟩
  rintro ⟨C,hC⟩ W hw _
  obtain ⟨j,hj⟩ := contains B hw
  refine ⟨C*(j+1)^d,fun n ↦ ?_⟩
  have h := enlarge I (B.fg.pow j) hj n
  have he : size I (B.V^j) n = size I B.V (j*n) := by
    rw [size,size,image,image,pow_mul]
  rw [he] at h
  refine (h.trans (hC _)).trans ?_
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _)

end BMSZ.Theory.MixedBound
