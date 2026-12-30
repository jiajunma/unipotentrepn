import CombUnipotent.LeviExtension.ImageSeriesClass
import CombUnipotent.Orbit.Eigenflag.CompletedLine
import CombUnipotent.Orbit.Eigenflag.CartanEquations

/-! # Rewriting by ht, hp, and hqt proves the formula for every d -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open BMSZ BMSZ.Orbit ClassicalSpace Levi MvPolynomial AdicCompletion

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    {ι : Type} [Fintype ι] (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    {D : Type} (q : D → MvPolynomial ι ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)
    {α : Type} (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] image_completion T xs k b)
    (p : D → image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- Rewriting by ht, hp, and hqt proves the formula for every d. -/
theorem image_series_time
    (hp : ∀ d f, p d (image_class T xs k b f) = q d f)
    (t : MvPolynomial ι ℂ)
    (ht : g (MvPowerSeries.X none) = image_class T xs k b t)
    (hqt : ∀ d, q d t = MvPowerSeries.X ()) :
    ∀ d, p d (g (MvPowerSeries.X none)) = MvPowerSeries.X () := by
  intro d
  rw [ht, hp d t, hqt d]

end BMSZ.Theory.LeviExtension.Effective
