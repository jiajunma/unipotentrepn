import CombUnipotent.Analytic.UnitGeometry
import CombUnipotent.Analytic.RegularActions
import CombUnipotent.Analytic.UnitConjugation
import CombUnipotent.Analytic.UnitLines
import CombUnipotent.Analytic.UnitLocal
import CombUnipotent.Analytic.UnitPeriods

/-! # Commuting logarithms, central scalar periods and adjoint stabilizers -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_exp_inv {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (x : R) :
    unitExp (-x) = (unitExp x)⁻¹ := by
  simpa using unit_exp_zsmul x (-1)

theorem unit_exp_sub_criterion {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {x y : R} (h : Commute x y) :
    unitExp (x - y) = 1 ↔ unitExp x = unitExp y := by
  have hneg : unitExp (-y) = (unitExp y)⁻¹ := by
    simpa using (unit_exp_zsmul y (-1 : ℤ))
  rw [sub_eq_add_neg, unit_exp_add h.neg_right, hneg, mul_inv_eq_one]

theorem scalar_exp_periods {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [Nontrivial R] (z w : ℂ) :
    unitExp (algebraMap ℂ R z) = unitExp (algebraMap ℂ R w) ↔ ∃ m : ℤ, z = w + m * (2 * π * Complex.I) := by
  constructor
  · intro h
    have h' := congrArg (fun u : Rˣ => (u : R)) h
    simp only [unit_exp_scalar] at h'
    exact (Complex.exp_eq_exp_iff_exists_int).mp ((algebraMap ℂ R).injective h')
  · intro h
    apply Units.ext
    simp only [unit_exp_scalar]
    exact congrArg (algebraMap ℂ R) ((Complex.exp_eq_exp_iff_exists_int).mpr h)

theorem scalar_translation_period {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (x : R) (m : ℤ) :
    unitExp (x + algebraMap ℂ R (m * (2 * π * Complex.I))) = unitExp x := by
  have hcomm : Commute x (algebraMap ℂ R (m * (2 * π * Complex.I))) :=
    (Algebra.commutes _ x).symm
  rw [unit_exp_add hcomm]
  apply Units.ext
  rw [Units.val_mul, unit_exp_scalar, Complex.exp_int_mul_two_pi_mul_I, map_one, mul_one]

theorem scalar_translation_adjoint {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (x v : R) (z : ℂ) :
    unitAdj R (unitExp (x + algebraMap ℂ R z)) v = unitAdj R (unitExp x) v := by
  rw [unit_exp_add (Algebra.commutes z x).symm, map_mul]
  change unitAdj R (unitExp x) (unitAdj R (unitExp (algebraMap ℂ R z)) v) =
    unitAdj R (unitExp x) v
  rw [unit_exp_scalar_action]

theorem scalar_translation_stabilizer {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (x : R)
    (z : ℂ) :
    unitAdj R u (x + algebraMap ℂ R z) = x + algebraMap ℂ R z ↔ unitAdj R u x = x := by
  rw [map_add, scalar_fixed_units]
  constructor
  · intro h
    exact add_right_cancel h
  · intro h
    rw [h]

end BMSZ.Counting.Analytic
