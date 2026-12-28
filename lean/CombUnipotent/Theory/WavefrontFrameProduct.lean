import CombUnipotent.Theory.WavefrontFrameRatio

/-! # Matrix multiplication in real parameter derivatives -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

def matrixBilinear : Chart V →L[ℝ] Chart V →L[ℝ] Chart V :=
  let M : Chart V →ₗ[ℝ] Chart V →ₗ[ℝ] Chart V := LinearMap.mk₂ ℝ matrixMul
    (fun _ _ _ ↦ by simp only [matrixMul,map_add,add_mul])
    (fun _ _ _ ↦ by simp only [matrixMul,← Complex.coe_smul,map_smul,smul_mul_assoc])
    (fun _ _ _ ↦ by simp only [matrixMul,map_add,mul_add])
    (fun _ _ _ ↦ by simp only [matrixMul,← Complex.coe_smul,map_smul,mul_smul_comm])
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp M)

theorem matrixMul_differentiable {f g : E → Chart V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun t ↦ matrixMul (f t) (g t)) x :=
  (matrixBilinear.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

theorem matrixMul_derivative {f g : E → Chart V}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    fderiv ℝ (fun t ↦ matrixMul (f t) (g t)) x v =
      matrixMul (f x) (fderiv ℝ g x v) + matrixMul (fderiv ℝ f x v) (g x) := by
  exact congrArg (fun a : E →L[ℝ] Chart V ↦ a v)
    (matrixBilinear.hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt).fderiv

end BMSZ.Theory.WavefrontRow.Incidence.Germs
