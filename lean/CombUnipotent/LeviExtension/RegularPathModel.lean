import CombUnipotent.LeviExtension.RegularPathRepresentative
import CombUnipotent.LeviExtension.RegularPathEquation
import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularOmegaVectorPoint
import CombUnipotent.LeviExtension.RegularOmegaPost
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOmegaConst
import CombUnipotent.LeviExtension.MatrixChartEntryEval

/-! # Vanishing at the inner regular point is propagated to the outer regular point -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct

variable {G Ω ι : Type} [Field Ω] [Algebra ℂ Ω] {A : Subalgebra ℂ (G → ℂ)}
    (χ : A →ₐ[ℂ] Ω)
    {M : Type} [AddCommGroup M] [Module ℂ M]
    (T : G → End ℂ M) (x : Ω ⊗[ℂ] M)
    {H U : Type} [AddCommGroup U] [Module ℂ U] {B : Subalgebra ℂ (H → ℂ)}
    (ξ : B →ₐ[ℂ] Ω) (S : H → End ℂ U) (y : Ω ⊗[ℂ] U)
    (j : (Ω ⊗[ℂ] U) →ₗ[Ω] (Ω ⊗[ℂ] M))
    (L : ι → (Ω ⊗[ℂ] M) →ₗ[Ω] Ω) (d : ι → Ω)

/-- Vanishing at the inner regular point is propagated to the outer regular point. -/
theorem regular_path_model
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ regular A M)
    (hS : ∀ m : U, (fun h ↦ S h m) ∈ regular B U)
    (F : MvPolynomial ι ℂ)
    (hF : ∀ (g : G) (h : H),
      MvPolynomial.aeval
        (fun i ↦ L i ((T g).baseChange Ω (x + j ((S h).baseChange Ω y))) + d i) F = 0) :
    MvPolynomial.aeval
      (fun i ↦
        L i (regularOperator (regularPointMap χ M) T
          (x + j (regularOperator (regularPointMap ξ U) S y))) + d i) F = 0 := by
  have hrep := regular_path_representative T x ξ S y j L d F hS hF
  exact regular_path_equation χ T
    (x + j (regularOperator (regularPointMap ξ U) S y)) hT L d F hrep

end BMSZ.Theory.LeviExtension.CompactBase
