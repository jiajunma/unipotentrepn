import CombUnipotent.Analytic.UnitModel

/-! # Commutator, weights and invariants under unit conjugation -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem adjoint_unit_bracket {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (x y : R) :
    unitAdj R u ⁅x, y⁆ = ⁅unitAdj R u x, unitAdj R u y⁆ := by
  let a := MulSemiringAction.toAlgEquiv ℂ R (ConjAct.toConjAct u)
  change a (x * y - y * x) = a x * a y - a y * a x
  rw [map_sub, map_mul, map_mul]

theorem fixed_unit_iff {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (x : R) :
    unitAdj R u x = x ↔ Commute (u : R) x := by
  change (u : R) * x * (↑u⁻¹ : R) = x ↔ (u : R) * x = x * (u : R)
  constructor
  · intro h
    have h' := congrArg (fun y : R => y * (u : R)) h
    calc
      (u : R) * x = ((u : R) * x * (↑u⁻¹ : R)) * (u : R) := by
        rw [mul_assoc, Units.inv_mul, mul_one]
      _ = x * (u : R) := h'
  · intro h
    calc
      (u : R) * x * (↑u⁻¹ : R) = (x * (u : R)) * (↑u⁻¹ : R) := by rw [h]
      _ = x := by rw [mul_assoc, Units.mul_inv, mul_one]

theorem unit_conjugate_product {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (x y : R) :
    unitAdj R u (x*y) = unitAdj R u x * unitAdj R u y := by
  exact map_mul (MulSemiringAction.toAlgEquiv ℂ R (ConjAct.toConjAct u)) x y

theorem unit_conjugate_power {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (x : R) (n : ℕ) :
    unitAdj R u (x^n) = (unitAdj R u x)^n := by
  exact map_pow (MulSemiringAction.toAlgEquiv ℂ R (ConjAct.toConjAct u)) x n

theorem scalar_fixed_units {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (z : ℂ) :
    unitAdj R u (algebraMap ℂ R z) = algebraMap ℂ R z := by
  exact (MulSemiringAction.toAlgEquiv ℂ R (ConjAct.toConjAct u)).commutes z

theorem adjoint_unit_weight {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] (u : Rˣ) (v : R) (a : ℂ) :
    unitAdj R u v = a • v ↔ (u : R) * v = a • (v * (u : R)) := by
  change (u : R) * v * (↑(u⁻¹) : R) = a • v ↔ _
  constructor
  · intro h
    have h' := congrArg (fun x : R => x * (u : R)) h
    simpa only [mul_assoc, Units.inv_mul, mul_one, smul_mul_assoc] using h'
  · intro h
    rw [h, smul_mul_assoc, mul_assoc, Units.mul_inv, mul_one]

end BMSZ.Counting.Analytic
