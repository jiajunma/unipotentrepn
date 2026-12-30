import CombUnipotent.LeviExtension.PathGraphCharacter
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.ChartSeriesMatrix
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # Injectivity is preserved by the supplied extension map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {X ι : Type} [AddCommGroup X] [Module ℂ X]
    (U : Submodule ℂ X) [Fintype ι] [DecidableEq ι]
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {B J Ω : Type} [CommRing B] [Algebra ℂ B] [Field Ω] [Algebra ℂ Ω]
    [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra (MvPolynomial ι ℂ) (B ⧸ I)] (hj : I ≤ RingHom.ker v)
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] B)
    (δ : MvPolynomial ι ℂ →+* B)
    {D : Type} (p : D → B →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- Injectivity is preserved by the supplied extension map. -/
theorem path_graph_assignment (hi : Function.Injective p) :
    Function.Injective (fun (a : D) ↦ (algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp (p a).toRingHom) := by
  intro a b h
  exact hi (path_graph_character (B := B) h)

end BMSZ.Theory.LeviExtension.Effective
