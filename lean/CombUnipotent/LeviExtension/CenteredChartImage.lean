import CombUnipotent.LeviExtension.CenteredChartComp
import CombUnipotent.LeviExtension.CenteredChartShift
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Composing with an invertible centered shift preserves its range -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable {X ι B : Type} [AddCommGroup X] [Module ℂ X] (U : Submodule ℂ X)
    [Fintype ι] [DecidableEq ι] (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ)) (u : ↥U)
    [CommRing B] [Algebra ℂ B] (a : MvPolynomial ι ℂ →ₐ[ℂ] B)

/-- Composing with an invertible centered shift preserves its range. -/
theorem centered_chart_image : Set.range (a.comp (centeredChartShift b (u, 0))) = Set.range a := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨centeredChartShift b (u, (0 : ℂ)) p, ?_⟩
    exact hp
  · rintro ⟨p, hp⟩
    refine ⟨centeredChartShift b (-(u, (0 : ℂ))) p, ?_⟩
    have hcomp := congrArg (fun f : MvPolynomial ι ℂ →ₐ[ℂ] B => f p)
      (centered_chart_comp (b := b) (u := u) (a := a))
    exact hcomp.trans hp

end BMSZ.Theory.LeviExtension.Effective
