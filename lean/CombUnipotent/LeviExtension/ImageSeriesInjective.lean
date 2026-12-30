import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # Injectivity on the image classes implies injectivity of the completed maps -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open BMSZ.Orbit.Eigenflag
open scoped TensorProduct

open BMSZ BMSZ.Orbit ClassicalSpace Levi MvPolynomial AdicCompletion

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} (T : Module.End ℂ V) (xs : DualPart) (k : ℕ)
    {ι : Type} [Fintype ι] (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (q : MvPolynomial ι ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ)

/-- Injectivity on the image classes implies injectivity of the completed maps. -/
theorem image_series_injective
    {D : Type}
    (f : D → (MvPolynomial ι ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ))
    (p : D → (image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ))
    (hp : ∀ i x, p i (image_class T xs k b x) = f i x) :
    Function.Injective f → Function.Injective p := by
  intro hf i j hij
  apply hf
  apply AlgHom.ext
  intro x
  calc
    f i x = p i (image_class T xs k b x) := (hp i x).symm
    _ = p j (image_class T xs k b x) := by rw [hij]
    _ = f j x := hp j x

end BMSZ.Theory.LeviExtension.Effective
