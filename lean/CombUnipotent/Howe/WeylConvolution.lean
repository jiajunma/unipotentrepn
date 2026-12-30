import CombUnipotent.Howe.WeylUnit

/-! # Multiply an actual finite character by the Weyl denominator -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall RealTorus.Coherent
open scoped Classical

variable {D : LieData} {B : Flag D} {R : B.Roots} {I : Type} {Y : HighestLabels B I}

namespace Flag.Roots
variable (R : B.Roots)

variable {ν : B.Weight} {M : Fibre D.U} {n : ℕ} {b : Basis (Fin n) ℂ M.V}
  {v : Fin n → B.Weight}

theorem difference_translate (l : List R.positive) (p : B.Weight → ℂ) (β μ : B.Weight) :
    R.difference l (fun x ↦ p (x-β)) μ = R.difference l p (μ-β) := by
  induction l generalizing μ with
  | nil => rfl
  | cons a l ih =>
    rw [R.difference_step,R.difference_step,ih,ih,add_sub_right_comm]

theorem finite_profile (he : B.EigenBasis (M := M) b v) :
    R.profile M = ∑ i, fun μ ↦ irrBasis B.Weight R.rho (μ-v i) := by
  funext μ
  rw [profile,finite_weight_count he,Multiset.count_map,← Finset.filter_val,
    Finset.card_val,Finset.card_filter,Nat.cast_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [B.delta]
  simp [sub_eq_iff_eq_add,add_comm]

variable [Fintype R.weyl]

theorem alternant_product (hq : R.IsSimpleQuotient ν M) (hr : R.RegularWeight ν)
    (he : B.EigenBasis (M := M) b v) :
    R.alternant ν =
      ∑ i, ∑ w : R.weyl, R.wsign w • irrBasis B.Weight (w.val R.rho + v i) := by
  let : FiniteDimensional ℂ M.V := Module.Finite.of_basis b
  ext μ
  change (⇑(R.alternant ν) : B.Weight → ℂ) μ = _
  rw [← R.finite_alternant hq hr,R.finite_profile he,map_sum,Finset.sum_apply,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have h : R.denominator (fun x ↦ irrBasis B.Weight R.rho (x-v i)) μ =
      R.denominator (irrBasis B.Weight R.rho) (μ-v i) :=
    R.difference_translate _ _ _ _
  rw [h,R.weyl_denominator,alternant,sum_apply,sum_apply]
  apply Finset.sum_congr rfl
  intro w _
  rw [smul_apply,smul_apply,B.delta,B.delta,sub_eq_iff_eq_add]

/-- The homogeneous coefficient of the Weyl numerator with the factorial removed. -/
def altMoment (ν : B.Weight) (H : B.h) (d : ℕ) :=
  ∑ w : R.weyl, R.wsign w * (w.val ν H)^d

theorem altMoment_apply (ν : B.Weight) (H : B.h) (d : ℕ) :
    B.evaluatePowers d (R.alternant ν) H = R.altMoment ν H d := by
  rw [altMoment,alternant,map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [map_smul,B.evaluate_delta,Pi.smul_apply,Pi.pow_apply,smul_eq_mul]

theorem finite_powers (hq : R.IsSimpleQuotient ν M) (hr : R.RegularWeight ν)
    (he : B.EigenBasis (M := M) b v) (H : B.h) (d : ℕ) :
    R.altMoment ν H d =
      ∑ i, ∑ w : R.weyl, R.wsign w * (w.val R.rho H + v i H) ^ d := by
  rw [← R.altMoment_apply,R.alternant_product hq hr he,map_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum,Finset.sum_apply]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [map_smul,B.evaluate_delta,Pi.smul_apply,Pi.pow_apply,smul_eq_mul,LinearMap.add_apply]

end Flag.Roots

end BMSZ.Counting.Continuation.AV
