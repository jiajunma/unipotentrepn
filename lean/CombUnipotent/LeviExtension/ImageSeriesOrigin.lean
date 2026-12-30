import CombUnipotent.Orbit.Eigenflag.CartanEquations
import CombUnipotent.Orbit.Eigenflag.CompletedLine

/-! # The two algebra homomorphisms agree on every variable -/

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

/-- The two algebra homomorphisms agree on every variable. -/
theorem image_series_origin (hO : ∀ i, origin Unit ℂ (q (X i)) = 0) : (origin Unit ℂ).comp q = MvPolynomial.aeval (fun _ : ι ↦ (0 : ℂ)) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [hO i]

end BMSZ.Theory.LeviExtension.Effective
