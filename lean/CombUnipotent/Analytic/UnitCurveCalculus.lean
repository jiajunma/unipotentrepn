import CombUnipotent.Analytic.UnitGeometry
import CombUnipotent.Analytic.RegularActions
import CombUnipotent.Analytic.UnitConjugation
import CombUnipotent.Analytic.UnitLines
import CombUnipotent.Analytic.UnitLocal

/-! # Local extension, translation and uniqueness for unit curves -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_curve_inverse {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (x : R) (t : ℂ) :
    unitCurve φ x t * unitCurve φ x (-t) = 1 := by
  unfold unitCurve
  change ↑(φ (unitExp (t • x)) * φ (unitExp ((-t) • x))) = (1 : S)
  rw [← map_mul, ← unit_exp_line, add_neg_cancel, zero_smul, unit_exp_zero, map_one]
  rfl

theorem curve_derivative_shift {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (x : R) (v : S)
    (hd : HasDerivAt (unitCurve φ x) v 0) (t : ℂ) :
    HasDerivAt (unitCurve φ x) (unitCurve φ x t * v) t := by
  have hshift : HasDerivAt (fun z : ℂ => z - t) 1 t :=
    (hasDerivAt_id' t).sub_const t
  have ho : HasDerivAt (unitCurve φ x) v (t - t) := by
    simpa only [sub_self] using hd
  have hc := HasDerivAt.scomp (h := fun z : ℂ => z - t) t ho hshift
  rw [one_smul] at hc
  have hm := hc.const_mul (unitCurve φ x t)
  have heq : (fun z : ℂ => unitCurve φ x t * unitCurve φ x (z - t)) =
      unitCurve φ x := by
    funext z
    unfold unitCurve
    rw [← Units.val_mul, ← map_mul, ← unit_exp_line, add_comm t (z - t),
      sub_add_cancel]
  change HasDerivAt (fun z : ℂ => unitCurve φ x t * unitCurve φ x (z - t))
    (unitCurve φ x t * v) t at hm
  rw [heq] at hm
  exact hm

end BMSZ.Counting.Analytic
