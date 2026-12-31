import CombUnipotent.LeviExtension.AmbientPathModel
import CombUnipotent.LeviExtension.GeometricReadBaseChange
import CombUnipotent.LeviExtension.MatrixChartEntryEval
import CombUnipotent.LeviExtension.RegularOmegaVectorMem
import CombUnipotent.LeviExtension.RegularOmegaVectorPoint
import CombUnipotent.LeviExtension.RegularOmegaPost
import CombUnipotent.LeviExtension.RegularPost
import CombUnipotent.LeviExtension.RegularOmegaConst

/-! # Identify q with evaluation at the ambient weights and apply the ambient path model -/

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

/-- Identify q with evaluation at the ambient weights and apply the ambient path model. -/
theorem ambient_path_eval
    (hT : ∀ m : M, (fun g ↦ T g m) ∈ regular A M)
    (hS : ∀ u : U, (fun h ↦ S h u) ∈ regular B U)
    (F : MvPolynomial ι ℂ)
    (hF : ∀ (g : G) (h : H) (a : ℂ), MvPolynomial.aeval (fun i ↦ L i (T g (a • x + j (S h y))) + (d i + a * e i)) F = 0)
    (c : Ω)
    (q : MvPolynomial ι ℂ →ₐ[ℂ] Ω)
    (hq : ∀ i, q (MvPolynomial.X i) = geometricRead Ω (L i) ((regularOperator (regularPointMap χ M) T) (c • ((1 : Ω) ⊗ₜ[ℂ] x) + (j.lTensor Ω) ((regularOperator (regularPointMap ξ U) S) ((1 : Ω) ⊗ₜ[ℂ] y)))) + (algebraMap ℂ Ω (d i) + c * algebraMap ℂ Ω (e i))) :
    q F = 0 := by
  have hqa : q = MvPolynomial.aeval (fun i ↦
      geometricRead Ω (L i)
        ((regularOperator (regularPointMap χ M) T)
          (c • ((1 : Ω) ⊗ₜ[ℂ] x) +
            (j.lTensor Ω)
              ((regularOperator (regularPointMap ξ U) S)
                ((1 : Ω) ⊗ₜ[ℂ] y)))) +
          (algebraMap ℂ Ω (d i) + c * algebraMap ℂ Ω (e i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simpa only [MvPolynomial.aeval_X] using hq i
  rw [hqa]
  exact ambient_path_model
    (χ := χ) (ξ := ξ) (T := T) (S := S) (j := j) (x := x) (y := y)
    (L := L) (d := d) (e := e) hT hS F hF c

end BMSZ.Theory.LeviExtension.CompactBase
