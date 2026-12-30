import CombUnipotent.LeviExtension.PathSeriesInclusion
import CombUnipotent.LeviExtension.ChartSeriesCharacter
import CombUnipotent.LeviExtension.ChartSeriesMatrix
import CombUnipotent.Orbit.Eigenflag.UniqueBranch

/-! # Injectivity of Y forces injectivity of p -/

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

/-- Injectivity of Y forces injectivity of p. -/
theorem path_graph_read [FiniteDimensional ℂ X] (Y : D → Ω ⊗[ℂ] X) (hY : ∀ a (l : Dual ℂ X), algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω (((algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp (p a).toRingHom) (δ (matrixChartPolynomial b (matrixChartEntry U (some l))))) = read l (Y a)) : Function.Injective Y → Function.Injective p := by
  intro hYinj
  have hinj := path_series_inclusion U b δ (fun a => (algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp (p a).toRingHom) Y hY hYinj
  intro a a' hp
  exact hinj (congrArg (fun f : B →ₐ[ℂ] MvPowerSeries Unit ℂ => (algebraMap (MvPowerSeries Unit ℂ) (FractionRing (MvPowerSeries Unit ℂ))).comp f.toRingHom) hp)

end BMSZ.Theory.LeviExtension.Effective
