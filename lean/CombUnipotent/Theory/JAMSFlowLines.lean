import CombUnipotent.Theory.JAMSFlow

/-! # Exponential group law and the matrix derivative of conjugation -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open BMSZ.Counting.Analytic
open scoped Matrix.Norms.Operator

theorem expPath_zero {f : Family} {n : ℕ} (x : f.Lie n) :
    expPath x 0 = 1 := by
  apply Subtype.ext
  change unitExp ((0 : ℂ) • x.val) = 1
  rw [zero_smul, unit_exp_zero]

theorem curve_zero {f : Family} {n : ℕ} (x : f.Lie n) (u : f.U n) :
    curve x u 0 = u := by
  have h : expPath x 0 = 1 := by
    apply Subtype.ext
    change unitExp ((0 : ℂ) • x.val) = 1
    rw [zero_smul, unit_exp_zero]
  unfold curve
  rw [h, map_one]
  rfl

theorem onLie_deriv {f : Family} {n : ℕ} (x : f.Lie n) (y : f.Lie n) :
    HasDerivAt (fun t : ℂ ↦ (onLie (expPath x t) y).val) (⁅x, y⁆ : f.Lie n).val 0 := by
  exact conjugate_deriv x.val y.val
    (p := fun t : ℂ => (unitExp (t • x.val)).val)
    (q := fun t : ℂ => (unitExp (t • x.val)).inv)
    (unit_exp_deriv_line x.val)
    (exp_inverse_deriv x.val)
    (by simp [zero_smul, unit_exp_zero])
    (by simp [zero_smul, unit_exp_zero])

theorem curve_smul {f : Family} {n : ℕ} (x : f.Lie n) (c t : ℂ) :
    curve x (algebraMap ℂ (f.U n) c) t = algebraMap ℂ (f.U n) c := by
  exact (f.fullAction n (expPath x t)).commutes c

theorem expPath_add {f : Family} {n : ℕ} (x : f.Lie n) (s t : ℂ) :
    expPath x (s + t) = expPath x s * expPath x t := by
  apply Subtype.ext
  change unitExp ((s + t) • x.val) = unitExp (s • x.val) * unitExp (t • x.val)
  rw [add_smul]
  exact unit_exp_add (((Commute.refl x.val).smul_left s).smul_right t)

end BMSZ.Theory.Paper.JAMS.Family
