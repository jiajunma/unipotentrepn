import CombUnipotent.LeviExtension.ImageSeriesClass
import CombUnipotent.Orbit.Eigenflag.CompletedLine
import CombUnipotent.Orbit.Eigenflag.CartanEquations

/-! # Each selected generator maps to zero under every p d -/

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

/-- Each selected generator maps to zero under every p d. -/
theorem image_series_orbit
    (hp : ∀ (d : D) (f : MvPolynomial ι ℂ), p d (image_class T xs k b f) = q d f)
    (W : α → MvPolynomial ι ℂ)
    (hw : ∀ (i : α), g (MvPowerSeries.X (some i)) = image_class T xs k b (W i))
    (hqw : ∀ (d : D) (i : α), q d (W i) = 0) :
    ∀ (d : D) (i : α), p d (g (MvPowerSeries.X (some i))) = 0 := by
  intro d i
  rw [hw i, hp d (W i), hqw d i]

end BMSZ.Theory.LeviExtension.Effective
