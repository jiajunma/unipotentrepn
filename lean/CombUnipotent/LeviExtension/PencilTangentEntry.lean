import CombUnipotent.LeviExtension.CayleyPathValue

/-! # Apply rational-value uniqueness after mapping by u and then take the snd component -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

variable {E W σ : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] [Finite σ] (e : E ≃ₗ[ℂ] (σ → ℂ)) (F : E → W)
    (q : MvPowerSeries σ ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)
    (D : MvPowerSeries Unit ℂ ⊗[ℂ] W)
    (u : MvPowerSeries Unit ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ) (x : W)

/-- Apply rational-value uniqueness after mapping by u and then take the snd component. -/
theorem pencil_tangent_entry
    (hD : ∀ l : Dual ℂ W, rational_value e (fun j ↦ q (MvPowerSeries.X j)) (fun y ↦ l (F y)) (read l D))
    (h : variation e (fun j ↦ u (q (MvPowerSeries.X j))) F x) :
    ∀ l : Dual ℂ W, (u (read l D)).snd = l x := by
  intro l
  exact congrArg TrivSqZeroExt.snd
    (rational_value.unique (((local_point.series σ).map q).map u)
      ((hD l).map u) (h l))

end BMSZ.Theory.LeviExtension.Effective
