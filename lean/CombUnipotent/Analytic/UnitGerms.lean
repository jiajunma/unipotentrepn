import CombUnipotent.Analytic.UnitGeometry
import CombUnipotent.Analytic.RegularActions
import CombUnipotent.Analytic.UnitConjugation
import CombUnipotent.Analytic.UnitLines
import CombUnipotent.Analytic.UnitLocal

/-! # Spectra of the regular representation and unit homomorphisms on their open domain -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem regular_spectrum {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (x : R) :
    spectrum ℂ (Algebra.lmul ℂ R x) = spectrum ℂ x := by
  ext z
  rw [spectrum.mem_iff, spectrum.mem_iff, ← (Algebra.lmul ℂ R).commutes z,
    ← map_sub, Algebra.lmul_isUnit_iff]

theorem regular_parameter_open {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (x : R) :
    IsOpen (singularParameters x)ᶜ := by
  have h : (singularParameters x)ᶜ =
      (fun z : ℂ => 1 - z • x) ⁻¹' {y : R | IsUnit y} := by
    ext z
    simp [singularParameters]
  rw [h]
  exact (Units.isOpen : IsOpen {y : R | IsUnit y}).preimage
    (continuous_const.sub (continuous_id.smul continuous_const))

theorem extension_on_unit {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {S : Type*} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (u : Rˣ) :
    unitExtension φ (u:R) = ↑(φ u) := by
  classical
  unfold unitExtension
  rw [dif_pos u.isUnit]
  have h : u.isUnit.unit = u := Units.ext rfl
  rw [h]

theorem unit_curve_add {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {S : Type*}
    [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : Rˣ →* Sˣ) (x : R) (t s : ℂ) :
    unitCurve φ x (t+s) = unitCurve φ x t * unitCurve φ x s := by
  unfold unitCurve
  rw [unit_exp_line x t s, map_mul]
  rfl

end BMSZ.Counting.Analytic
