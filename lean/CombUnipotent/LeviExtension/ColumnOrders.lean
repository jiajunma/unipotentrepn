import CombUnipotent.LeviExtension.ColumnChoice
import Mathlib.Algebra.GroupWithZero.Divisibility

/-! # Arbitrary pole orders and the empty block in the compact calculation -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Columns
open Polynomial Matrix

attribute [local instance] origin_prime

theorem parameter_nonzero : parameter ≠ 0 := by
  intro h
  apply X_ne_zero (R := ℂ)
  apply IsLocalization.injective Scalars origin.primeCompl_le_nonZeroDivisors
  rw [map_zero]
  exact h

theorem parameter_nonunit : ¬ IsUnit parameter := by
  intro hu
  have he := (IsLocalization.AtPrime.isUnit_to_map_iff Scalars origin X).mp hu
  exact he (show X ∈ origin from eval_X)

/-- A column with symbol 1 may require any prescribed positive number
of powers. Its image in the ambient special fibre then vanishes. -/
theorem exact_order (b : ℕ) :
    ∃ p : Plane, p.IsHomogeneous b ∧ atSymbol p = 1 ∧
      (∀ n : ℕ, coeffMap (atFibre p) ∣ parameter ^ n ↔ b ≤ n) ∧
      (0 < b → (atFibre p).eval 0 = 0) := by
  let p : Plane := MvPolynomial.X 1 ^ b
  have hp : atFibre p = X ^ b := by simp [p,atFibre]
  refine ⟨p,MvPolynomial.isHomogeneous_X_pow _ _,by simp [p,atSymbol],?_,?_⟩
  · intro n
    rw [hp,map_pow]
    exact pow_dvd_pow_iff parameter_nonzero parameter_nonunit
  · intro hb
    rw [hp,eval_pow,eval_X,zero_pow hb.ne']

/-- No column or choice of a distinguished coordinate for a zero space. -/
theorem empty_minor (B : Matrix (Fin 0) (Fin 0) Plane) :
    (atFibre.mapMatrix B).det = 1 := Matrix.det_isEmpty

end BMSZ.Theory.LeviExtension.Columns
