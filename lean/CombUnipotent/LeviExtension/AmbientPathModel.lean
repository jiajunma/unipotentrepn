import CombUnipotent.LeviExtension.RegularPathModel
import CombUnipotent.LeviExtension.AmbientPathPolynomial
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularOmegaVectorPoint
import CombUnipotent.LeviExtension.RegularOmegaPost
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOmegaConst

/-! # Transfer the ordinary polynomial relations to the ambient geometric path -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective
open scoped TensorProduct
variable {Ω M U ι : Type} [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup U] [Module ℂ U]
    {G H : Type} {A : Subalgebra ℂ (G → ℂ)} {B : Subalgebra ℂ (H → ℂ)}
    (χ : A →ₐ[ℂ] Ω) (ξ : B →ₐ[ℂ] Ω)
    (T : G → End ℂ M) (S : H → End ℂ U) (j : U →ₗ[ℂ] M)
    (x : M) (y : U) (L : ι → Dual ℂ M) (d e : ι → ℂ)

/-- Transfer the ordinary polynomial relations to the ambient geometric path. -/
theorem ambient_path_model
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ regular A M)
    (hS : ∀ u : U, (fun h ↦ S h u) ∈ regular B U)
    (F : MvPolynomial ι ℂ)
    (hF : ∀ (g : G) (h : H) (a : ℂ), MvPolynomial.aeval (fun i ↦ L i (T g (a • x + j (S h y))) + (d i + a * e i)) F = 0)
    (c : Ω) :
    MvPolynomial.aeval (fun i ↦ geometricRead Ω (L i) (regularOperator (regularPointMap χ M) T (c • ((1 : Ω) ⊗ₜ[ℂ] x) + j.lTensor Ω (regularOperator (regularPointMap ξ U) S ((1 : Ω) ⊗ₜ[ℂ] y)))) + (algebraMap ℂ Ω (d i) + c * algebraMap ℂ Ω (e i))) F = 0 := by
  refine regular_path_model χ T (c • ((1 : Ω) ⊗ₜ[ℂ] x)) ξ S
    ((1 : Ω) ⊗ₜ[ℂ] y) (j.baseChange Ω) (fun i ↦ geometricRead Ω (L i))
    (fun i ↦ algebraMap ℂ Ω (d i) + c * algebraMap ℂ Ω (e i)) hT hS F ?_
  intro g h
  exact ambient_path_polynomial (T g) (S h) j x y L d e F (hF g h) c

end BMSZ.Theory.LeviExtension.CompactBase
