import CombUnipotent.Theory.WavefrontVerticalNorm

/-! # Matrix multiplication and uniform properness in coordinates -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

def matrixMul (x y : Chart V) := chart (chart.symm x * chart.symm y)

theorem matrixMul_apply (X Y : Module.End ℂ V) :
    matrixMul (chart X) (chart Y) = chart (X * Y) := by simp [matrixMul]

theorem matrixMul_continuous : Continuous (Function.uncurry (matrixMul (V := V))) := by
  let M : Chart V →ₗ[ℂ] Chart V →ₗ[ℂ] Chart V := LinearMap.mk₂ ℂ matrixMul
    (fun _ _ _ ↦ by simp only [matrixMul,map_add,add_mul])
    (fun _ _ _ ↦ by simp only [matrixMul,map_smul,smul_mul_assoc])
    (fun _ _ _ ↦ by simp only [matrixMul,map_add,mul_add])
    (fun _ _ _ ↦ by simp only [matrixMul,map_smul,mul_smul_comm])
  let A : Chart V →ₗ[ℂ] Chart V →L[ℂ] Chart V := toContinuousLinearMap.toLinearMap.comp M
  exact (A.continuous_of_finiteDimensional.comp continuous_fst).clm_apply continuous_snd

theorem conjugation_comparison (C : ClassicalSpace V) (P : Submodule ℂ V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (x : Chart V) (v : Vertical C P),
      ‖x + chart v.R‖ ≤ A * ‖act x v‖ := by
  obtain ⟨A,hA,h⟩ := conjugation_lower C
  refine ⟨A,hA,fun x v ↦ ?_⟩
  simpa only [act,map_add,LinearEquiv.apply_symm_apply] using h v.k (chart.symm x + v.R)

theorem vertical_proper (C : ClassicalSpace V) (P : Submodule ℂ V) (x : Chart V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ v : Vertical C P,
      1 + ‖chart v.R‖ ≤ A * (1 + ‖act x v‖) := by
  obtain ⟨A,hA,h⟩ := conjugation_comparison C P
  refine ⟨1 + ‖x‖ + A,by positivity,fun v ↦ ?_⟩
  have hb : ‖chart v.R‖ ≤ ‖x + chart v.R‖ + ‖x‖ := by
    simpa only [add_sub_cancel_left] using norm_sub_le (x + chart v.R) x
  nlinarith [h x v, norm_nonneg (act x v), mul_nonneg (norm_nonneg x) (norm_nonneg (act x v))]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
