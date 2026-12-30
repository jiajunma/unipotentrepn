import CombUnipotent.LeviExtension.LineEvaluation
import CombUnipotent.LeviExtension.AxisRetraction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-! # Preservation of a compact span -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module MvPolynomial

/-- A commuting linear map fixing the initial vector fixes each of its translates and their span. -/
theorem fibre_translates_fixed {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
    {G : Type} [Group G] (ρ : G →* End Plane Y) (P : End ℂ Y)
    (hk : ∀ k x, P (ρ k x) = ρ k (P x)) {x y : Y} (hy : y ∈ translates ρ x)
    (hx : P x = x) :
  P y = y := by
  unfold translates at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨k, rfl⟩ := hz
    rw [hk, hx]
  | zero => exact map_zero P
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, ha]

end BMSZ.Theory.LeviExtension.CompactLift
