import CombUnipotent.LeviExtension.LineEvaluation
import CombUnipotent.LeviExtension.AxisRetraction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-! # The filtration parameter in the compact blocks -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module MvPolynomial

/-- Finite reconstruction makes multiplication by the filtration parameter injective. -/
theorem fibre_cancel_parameter {Y : Type} [AddCommGroup Y] [Module Plane Y]
    {J : Type} {ι : J → Type} (π : ∀ j, Y →ₗ[Plane] (ι j → Plane))
    (b : ∀ j, (ι j → Plane) →ₗ[Plane] Y)
    (hS : ∀ y, ∃ S : Finset J, ∑ j ∈ S, b j (π j y) = y) :
  Function.Injective (fun y : Y ↦ Columns.t • y) := by
  intro y z h
  apply sub_eq_zero.mp
  have hh : Columns.t • (y - z) = 0 := by
    rw [smul_sub]
    exact sub_eq_zero.mpr h
  have hp : ∀ j, π j (y - z) = 0 := by
    intro j
    have hj := congrArg (π j) hh
    rw [map_smul, map_zero] at hj
    funext i
    have hi : Columns.t * π j (y - z) i = 0 := congrFun hj i
    exact (mul_eq_zero.mp hi).resolve_left inducing_coordinates.nonzero
  obtain ⟨S, hS'⟩ := hS (y - z)
  rw [← hS']
  apply Finset.sum_eq_zero
  intro j _
  rw [hp j, map_zero]

end BMSZ.Theory.LeviExtension.CompactLift
