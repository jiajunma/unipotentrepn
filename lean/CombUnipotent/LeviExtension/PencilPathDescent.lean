import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.CartanEquations

/-! # Injectivity of u descends the vanishing of u.comp q to vanishing of q -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open BMSZ.Orbit BMSZ.Orbit.Eigenflag
open ClassicalSpace Levi

variable {V S Ω : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} (T : End ℂ V) (xs : DualPart) (k : ℕ)
    {ι : Type} [Fintype ι] (b : (Q.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (q : MvPolynomial ι ℂ →ₐ[ℂ] S) (u : S →ₐ[ℂ] Ω)

/-- Injectivity of u descends the vanishing of u.comp q to vanishing of q. -/
theorem pencil_path_descent (hu : Function.Injective u)
    (h : ∀ F : MvPolynomial ι ℂ, (∀ z ∈ incidence_image Q T xs k, T + z.1.val ∈ Q.p → MvPolynomial.aeval (b z) F = 0) → (u.comp q) F = 0) :
    ∀ F : MvPolynomial ι ℂ, (∀ z ∈ incidence_image Q T xs k, T + z.1.val ∈ Q.p → MvPolynomial.aeval (b z) F = 0) → q F = 0 := by
  intro F hF
  apply hu
  rw [map_zero]
  exact h F hF

end BMSZ.Theory.LeviExtension.CompactBase
