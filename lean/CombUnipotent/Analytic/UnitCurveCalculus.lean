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

theorem extension_preserves_product {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) {x y : R}
    (hx : IsUnit x) (hy : IsUnit y) :
    unitExtension φ (x*y) = unitExtension φ x * unitExtension φ y := by
  classical
  unfold unitExtension
  rw [dif_pos (hx.mul hy), dif_pos hx, dif_pos hy]
  have hunit : (hx.mul hy).unit = hx.unit * hy.unit := by
    apply Units.ext
    rfl
  rw [hunit, map_mul]
  rfl

theorem extension_near_identity {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) {F : R → S}
    (hf : ∀ u : Rˣ, F (u:R) = ↑(φ u)) :
    F =ᶠ[𝓝 1] unitExtension φ := by
  filter_upwards [Units.isOpen.mem_nhds isUnit_one] with x hx
  rw [unitExtension, dif_pos hx]
  exact hf hx.unit

theorem unit_derivative_unique {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (A : R →L[ℂ] S)
    (h : UnitDerivative φ A) {B : R →L[ℂ] S} (hb : UnitDerivative φ B) :
    A = B := by
  unfold UnitDerivative at h hb
  exact h.unique hb

theorem unit_curve_commute {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (x : R) (t s : ℂ) :
    Commute (unitCurve φ x t) (unitCurve φ x s) := by
  have h (a b : ℂ) : unitCurve φ x (a + b) = unitCurve φ x a * unitCurve φ x b := by
    simp only [unitCurve, unit_exp_line, map_mul, Units.val_mul]
  show unitCurve φ x t * unitCurve φ x s = unitCurve φ x s * unitCurve φ x t
  calc
    unitCurve φ x t * unitCurve φ x s = unitCurve φ x (t + s) := (h t s).symm
    _ = unitCurve φ x (s + t) := by rw [add_comm t s]
    _ = unitCurve φ x s * unitCurve φ x t := h s t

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

theorem curve_ode_identity {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (x : R) (v : S)
    (hd : ∀ t : ℂ, HasDerivAt (fun z : ℂ => unitCurve φ x z * NormedSpace.exp (z • (-v))) 0 t)
    (t : ℂ) :
    unitCurve φ x t * NormedSpace.exp (t • (-v)) = 1 := by
  have h := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) t 0
  simpa [unitCurve, unit_exp_zero, NormedSpace.exp_zero] using h

end BMSZ.Counting.Analytic
