import CombUnipotent.Theory.MixedBoundHilbertProjection

/-! # Dimension of the entire graded truncation -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis.SectionTen Analysis.SectionTen.Moment Analysis.SectionTen.InductionStep
open Module
open scoped Classical
open Submodule

variable {R : Type} [Ring R] [Algebra ℂ R]
  (B : Filtered R) (I : TwoSidedIdeal R) (n : ℕ)


def truncation : ℕ → Submodule ℂ (GradedQuotient B I)
  | 0 => ⊥
  | m+1 => truncation m ⊔ principal_space B I m

theorem truncated_finite : Module.Finite ℂ (truncation B I n) := by
  induction n with
  | zero => rw [truncation]; infer_instance
  | succ n ih =>
    have := principal_finite B I n
    rw [truncation]
    infer_instance

theorem truncation_le (k : ℕ) (h : k ≤ n) :
    truncation B I k ≤ (homogeneous B I n).ker := by
  induction k with
  | zero => rw [truncation]; exact bot_le
  | succ k ih =>
    rw [truncation]
    refine sup_le (ih (by omega)) ?_
    rintro _ ⟨x,rfl⟩
    exact component_ne B I n (by omega) x

theorem separate : truncation B I n ⊓ principal_space B I n = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  rintro _ ⟨hx,x,rfl⟩
  exact (component_equal B I n x).symm.trans
    (LinearMap.mem_ker.mp (truncation_le B I n n le_rfl hx))

theorem rank_truncation :
    finrank ℂ (truncation B I (n+1)) = size I B.V n := by
  rw [← hilbert_eq,hilbert]
  induction n with
  | zero =>
    rw [truncation,truncation,bot_sup_eq]
    simp
  | succ n ih =>
    have := truncated_finite B I (n+1)
    have := principal_finite B I (n+1)
    have h := finrank_sup_add_finrank_inf_eq (truncation B I (n+1)) (principal_space B I (n+1))
    rw [separate,finrank_bot,add_zero] at h
    rw [truncation,h,Finset.sum_range_succ,ih]

end BMSZ.Theory.MixedBound
