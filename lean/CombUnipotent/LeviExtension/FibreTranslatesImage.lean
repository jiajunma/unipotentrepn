import CombUnipotent.LeviExtension.LineEvaluation
import CombUnipotent.LeviExtension.AxisRetraction
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-! # Lifting a simultaneous compact translate -/

noncomputable section

namespace BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension BMSZ.Theory.LeviExtension.CompactLift
open BMSZ.Theory.LeviExtension.Columns Module MvPolynomial

/-- A linear image of a cyclic compact space contains the span of the images of the orbit vectors. -/
theorem fibre_translates_image {Y : Type} [AddCommGroup Y] [Module Plane Y] [Module ℂ Y] [IsScalarTower ℂ Plane Y]
    {G : Type} [Group G] (ρ : G →* End Plane Y)
    {T : Type} [AddCommGroup T] [Module ℂ T] (u : Y →ₗ[ℂ] T)
    (x : Y) {w : T} (hw : w ∈ Submodule.span ℂ (Set.range fun k ↦ u (ρ k x))) :
  ∃ y ∈ translates ρ x, u y = w := by
  have hle : Submodule.span ℂ (Set.range fun k ↦ u (ρ k x)) ≤
      (translates ρ x).map u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    refine ⟨ρ k x, ?_, rfl⟩
    apply Submodule.subset_span
    exact ⟨k, rfl⟩
  exact hle hw

end BMSZ.Theory.LeviExtension.CompactLift
