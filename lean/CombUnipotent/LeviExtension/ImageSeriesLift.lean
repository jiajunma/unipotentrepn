import CombUnipotent.LeviExtension.ImageSeriesClass
import CombUnipotent.Orbit.Eigenflag.CompletedLine
import CombUnipotent.Orbit.Eigenflag.CartanEquations

/-! # Choose the extending series lifts pointwise over the existing index type -/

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

/-- Choose the extending series lifts pointwise over the existing index type. -/
theorem image_series_lift {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {C : ClassicalSpace V} (T : Module.End ℂ V) (xs : DualPart) (k : ℕ) {ι : Type} [Fintype ι] (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)) {D : Type} (q : D → MvPolynomial ι ℂ →ₐ[ℂ] MvPowerSeries Unit ℂ) (hO : ∀ d i, origin Unit ℂ (q d (MvPolynomial.X i)) = 0) (hL : ∀ d, image_equations T xs k b ≤ RingHom.ker (q d).toRingHom) (hJ : ∀ d i, q d (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) = 0) : ∃ p : D → (image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ), (∀ d f, p d (image_class T xs k b f) = q d f) ∧ ∀ d, cartan_equations T xs k b ≤ RingHom.ker (p d).toRingHom := by
  have h : ∀ d, ∃ p : image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ,
      (∀ f, p (image_class T xs k b f) = q d f) ∧
        cartan_equations T xs k b ≤ RingHom.ker p.toRingHom := by
    intro d
    exact (image_series_class T xs k b (q d) (hO d) (hL d) (hJ d)).exists
  choose p hp using h
  refine ⟨p, ?_, ?_⟩
  · intro d f
    exact (hp d).1 f
  · intro d
    exact (hp d).2

end BMSZ.Theory.LeviExtension.Effective
