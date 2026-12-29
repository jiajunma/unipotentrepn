import CombUnipotent.Analytic.UnitModel

/-! # One-parameter subgroups and transport of the algebra exponential -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real
attribute [local instance] BMSZ.Counting.Analytic.assocComplexLie

theorem unit_exp_continuous {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] :
    Continuous (unitExp : R → Rˣ) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  apply Units.continuous_iff.mpr
  constructor
  · exact NormedSpace.exp_continuous
  · exact (NormedSpace.exp_continuous : Continuous (NormedSpace.exp : R → R)).comp continuous_neg

theorem unit_exp_zero {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] :
    unitExp (0 : R) = 1 := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  apply Units.ext
  change NormedSpace.exp (0 : R) = 1
  apply NormedSpace.exp_zero

theorem unit_exp_add {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {x y : R}
    (h : Commute x y) :
    unitExp (x+y) = unitExp x * unitExp y := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  apply Units.ext
  exact NormedSpace.exp_add_of_commute h

theorem unit_exp_conjugate {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (u : Rˣ)
    (x : R) :
    unitExp (unitAdj R u x) = u * unitExp x * u⁻¹ := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  apply Units.ext
  exact NormedSpace.exp_units_conj u x

theorem unit_exp_commute {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {x y : R}
    (h : Commute x y) :
    Commute (unitExp x) (unitExp y) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  apply Units.ext
  change NormedSpace.exp x * NormedSpace.exp y = NormedSpace.exp y * NormedSpace.exp x
  rw [← NormedSpace.exp_add_of_commute h, ← NormedSpace.exp_add_of_commute h.symm, add_comm x y]

theorem unit_exp_line {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (x : R)
    (s t : ℂ) :
    unitExp ((s+t) • x) = unitExp (s • x) * unitExp (t • x) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  rw [add_smul]
  apply Units.ext
  exact NormedSpace.exp_add_of_commute (((Commute.refl x).smul_left s).smul_right t)

theorem unit_exp_centralizes {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {x y : R} (h : Commute x y) :
    unitAdj R (unitExp x) y = y := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  have hc : y * (↑(unitExp x) : R) = (↑(unitExp x) : R) * y :=
    SemiconjBy.exp_right h.symm
  change (↑(unitExp x) : R) * y * (↑((unitExp x)⁻¹) : R) = y
  rw [← hc, mul_assoc, Units.mul_inv, mul_one]

theorem unit_exp_intertwine {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    {a x y : R} (h : SemiconjBy a x y) :
    a * ↑(unitExp x) = (↑(unitExp y) : R) * a := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  exact SemiconjBy.exp_right h

theorem unit_exp_hom {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] {S : Type*}
    [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S] (φ : R →ₐ[ℂ] S) (hc : Continuous φ) (x : R) :
    Units.map φ.toMonoidHom (unitExp x) = unitExp (φ x) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  letI : NormedAlgebra ℚ S := NormedAlgebra.restrictScalars ℚ ℂ S
  apply Units.ext
  first
  | exact NormedSpace.map_exp φ hc x
  | exact (NormedSpace.map_exp φ hc x).symm
  | exact NormedSpace.map_exp φ.toRingHom hc x
  | exact (NormedSpace.map_exp φ.toRingHom hc x).symm

theorem unit_exp_scalar {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R] (z : ℂ) :
    (↑(unitExp (algebraMap ℂ R z)) : R) = algebraMap ℂ R (Complex.exp z) := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.map_exp (algebraMap ℂ R) (continuous_algebraMap ℂ R) z).symm

theorem unit_exp_scalar_action {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    (z : ℂ) (v : R) :
    unitAdj R (unitExp (algebraMap ℂ R z)) v = v := by
  letI : NormedAlgebra ℚ R := NormedAlgebra.restrictScalars ℚ ℂ R
  let a : R := algebraMap ℂ R z
  have h : SemiconjBy v a a := (Algebra.commutes z v).symm
  have he : v * NormedSpace.exp a = NormedSpace.exp a * v := h.exp_right
  change NormedSpace.exp a * v * (↑(unitExp a)⁻¹ : R) = v
  rw [← he, mul_assoc]
  change v * ((↑(unitExp a) : R) * (↑(unitExp a)⁻¹ : R)) = v
  rw [Units.mul_inv, mul_one]

end BMSZ.Counting.Analytic
