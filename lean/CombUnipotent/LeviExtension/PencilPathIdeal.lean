import CombUnipotent.LeviExtension.PencilPathImage
import CombUnipotent.LeviExtension.PencilPathFixed
import CombUnipotent.LeviExtension.PencilPathDescent
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.Orbit.Eigenflag.CartanEquations

/-! # q kills the image ideal and all Cartan differences -/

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

/-- q kills the image ideal and all Cartan differences. -/
theorem pencil_path_ideal (ht : T ∈ Q.p) (hu : Function.Injective u) (h : ∀ F : MvPolynomial ι ℂ, (∀ z ∈ incidence_image Q T xs k, T + z.1.val ∈ Q.p → MvPolynomial.aeval (b z) F = 0) → (u.comp q) F = 0) : image_equations T xs k b ≤ RingHom.ker q.toRingHom ∧ ∀ i, q (MvPolynomial.X i - cartan_polynomial b (MvPolynomial.X i)) = 0 := by
  have hd := pencil_path_descent T xs k b q u hu h
  constructor
  · intro F hF
    change q F = 0
    exact hd F (pencil_path_image T xs k b hF)
  · intro i
    exact hd _ (pencil_path_fixed T xs k b ht i)

end BMSZ.Theory.LeviExtension.CompactBase
