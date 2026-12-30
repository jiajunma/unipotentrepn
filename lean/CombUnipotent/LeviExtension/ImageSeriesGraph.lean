import CombUnipotent.LeviExtension.ImageSeriesLift
import CombUnipotent.LeviExtension.ImageSeriesInjective
import CombUnipotent.Orbit.Eigenflag.CompletedLine
import CombUnipotent.Orbit.Eigenflag.CartanEquations

/-! # The individual series extensions assemble into an injective family -/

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

/-- The individual series extensions assemble into an injective family. -/
theorem image_series_graph (hO : ∀ d i, origin Unit ℂ (q d (MvPolynomial.X i)) = 0) (hL : ∀ d, image_equations T xs k b ≤ RingHom.ker (q d).toRingHom) (hJ : ∀ d i, q d (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) = 0) (hi : Function.Injective q) : ∃ p : D → image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ, (∀ d f, p d (image_class T xs k b f) = q d f) ∧ (∀ d, cartan_equations T xs k b ≤ RingHom.ker (p d).toRingHom) ∧ Function.Injective p := by
  obtain ⟨p, hp, hker⟩ := image_series_lift T xs k b q hO hL hJ
  exact ⟨p, hp, hker, image_series_injective T xs k b q p hp hi⟩

end BMSZ.Theory.LeviExtension.Effective
