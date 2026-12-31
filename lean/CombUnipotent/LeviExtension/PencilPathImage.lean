import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.CartanEquations

/-! # Vanishing on the incidence image gives the required polynomial vanishing -/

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

/-- Vanishing on the incidence image gives the required polynomial vanishing. -/
theorem pencil_path_image {F : MvPolynomial ι ℂ} (hF : F ∈ image_equations T xs k b) : ∀ z ∈ incidence_image Q T xs k, T + z.1.val ∈ Q.p → MvPolynomial.aeval (b z) F = 0 := by
  intro z hz _
  exact (mem_image_equations.mp hF) z hz

end BMSZ.Theory.LeviExtension.CompactBase
