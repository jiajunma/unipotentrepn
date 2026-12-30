import CombUnipotent.LeviExtension.ChartSeriesMatrix

/-! # Injectivity of Y implies injectivity of λ₀ -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

variable (α : Type) [Finite α] {X ι : Type} [AddCommGroup X] [Module ℂ X]
    (U : Submodule ℂ X) [Fintype ι] [DecidableEq ι]
    (b : (↥U × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {B J Ω : Type} [CommRing B] [Field Ω] [Algebra ℂ Ω]
    [Algebra (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (v : B →+* (J → MvPowerSeries (Option α) ℂ))
    (I : Ideal B) [Algebra (MvPolynomial ι ℂ) (B ⧸ I)] (hj : I ≤ RingHom.ker v)
    [IsScalarTower ℂ (FractionRing (MvPowerSeries Unit ℂ)) Ω]
    (g : MvPowerSeries (Option α) ℂ →+* B)
    (δ : MvPolynomial ι ℂ →+* B)
    {D : Type} («λ₀» : D → B →+* FractionRing (MvPowerSeries Unit ℂ))

/-- Injectivity of Y implies injectivity of λ₀. -/
theorem path_series_inclusion [FiniteDimensional ℂ X] (Y : D → Ω ⊗[ℂ] X)
    (hY : ∀ a : D, ∀ l : Dual ℂ X,
      algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω
        («λ₀» a (δ (matrixChartPolynomial b (matrixChartEntry U (some l))))) =
        read l (Y a)) :
    Function.Injective Y → Function.Injective «λ₀» := by
  intro hYinj a₁ a₂ hchar
  apply hYinj
  apply read_ext
  intro l
  have h := congrArg
    (fun f : B →+* FractionRing (MvPowerSeries Unit ℂ) =>
      f (δ (matrixChartPolynomial b (matrixChartEntry U (some l))))) hchar
  have h' := congrArg (algebraMap (FractionRing (MvPowerSeries Unit ℂ)) Ω) h
  exact (hY a₁ l).symm.trans (h'.trans (hY a₂ l))

end BMSZ.Theory.LeviExtension.Effective
