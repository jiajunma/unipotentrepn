import CombUnipotent.Analysis.IntegralTenDiagram

/-! # The positive Gram operator on the embedded first factor -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open SectionTen.InductionStep Symplectic ClassicalSpace
open LinearMap
variable {S A U R : ClassicalGroup} {l m n : ℕ}
  (d : OrthogonalSum R.space A.space U.space)
  {a : R.space.realGroup} {b : A.space.realGroup}
  (ha : d.Diagonal a b 1)

include ha

theorem gram : d.Diagonal (R.space.polarGram a) (A.space.polarGram b) 1 := by
  intro x
  apply d.e.symm.injective
  apply R.space.inverter.val.injective
  apply d.e.injective
  rw [d.e.symm_apply_apply]
  change d.e (R.space.inverter.val
    (R.space.inverter.val.symm (a.val.symm (R.space.L (a.val x))))) =
    d.e (R.space.L (d.e.symm _))
  rw [LinearEquiv.apply_symm_apply,ha.inverse d,d.quarter,d.quarter,d.e.apply_symm_apply,ha]
  apply Prod.ext
  · change b.val.symm (-A.space.L (b.val (d.e x).1)) =
      -A.space.inverter.val (A.space.inverter.val.symm _)
    rw [map_neg,LinearEquiv.apply_symm_apply]
    rfl
  · rfl

theorem gram_pow (k : ℕ) (x : R.V) :
    d.e (((R.space.polarGram a).val.toLinearMap ^ k) x) =
      (((A.space.polarGram b).val.toLinearMap ^ k) (d.e x).1,(d.e x).2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp]
    change d.e ((R.space.polarGram a).val _) = _
    rw [gram d ha,ih]
    rfl

theorem gram_trace (k : ℕ) :
    (trace ℂ R.V ((R.space.polarGram a).val.toLinearMap ^ k)).re =
      (trace ℂ A.V ((A.space.polarGram b).val.toLinearMap ^ k)).re + U.sig.dim := by
  have he : d.e.conj ((R.space.polarGram a).val.toLinearMap ^ k) =
      LinearMap.prodMap ((A.space.polarGram b).val.toLinearMap ^ k) (LinearMap.id : U.V →ₗ[ℂ] U.V) := by
    apply LinearMap.ext
    intro z
    change d.e (((R.space.polarGram a).val.toLinearMap ^ k) (d.e.symm z)) = _
    rw [gram_pow d ha,d.e.apply_symm_apply]
    rfl
  rw [← trace_conj' _ d.e,he,trace_prodMap',trace_id,U.rank,Complex.add_re,Complex.natCast_re]

end BMSZ.Analysis.Sharp
