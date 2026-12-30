import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.LeviExtension.ImageSeriesExtend
import CombUnipotent.LeviExtension.ImageSeriesRestriction
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # The extended series satisfies the Cartan kernel condition -/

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

/-- The extended series satisfies the Cartan kernel condition. -/
theorem image_series_class
    (hO : ∀ i, origin Unit ℂ (q (X i)) = 0)
    (hL : image_equations T xs k b ≤ RingHom.ker q.toRingHom)
    (hJ : ∀ i, q (X i - cartan_polynomial b (X i)) = 0) :
    ∃! p : image_completion T xs k b →ₐ[ℂ] MvPowerSeries Unit ℂ,
      (∀ f : MvPolynomial ι ℂ, p (image_class T xs k b f) = q f) ∧
        cartan_equations T xs k b ≤ RingHom.ker p.toRingHom := by
  obtain ⟨p, hp, huniq⟩ := image_series_extend T xs k b q hO hL
  refine ⟨p, ⟨hp, (image_series_restriction T xs k b q p hp).2 hJ⟩, ?_⟩
  intro r hr
  exact huniq r hr.1

end BMSZ.Theory.LeviExtension.Effective
