import CombUnipotent.Theory.WavefrontFrameVelocity

/-! # The extra determinant in nonconstant compact coordinates -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Module LinearMap BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS Analysis Isotropic
open Filter Topology MeasureTheory Analysis.SectionTen.Moment
open scoped Matrix Classical ContDiff NNReal ENNReal

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} {T X Y : Module.End ℂ V}

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable (a : FlagVelocity C P) (d : Basis ι ℝ (realRadical C P))

def velocityMatrix : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ radicalPhase C P (a.quotient (d i)) (d j)

theorem velocityMatrix_transpose :
    (velocityMatrix a d)ᵀ =
      (LinearMap.BilinForm.toMatrix d (radicalPhase C P))ᵀ *
        LinearMap.toMatrix d d a.quotient.toLinearMap := by
  let f := (radicalPhase C P).flip
  have h₁ : (velocityMatrix a d)ᵀ =
      LinearMap.BilinForm.toMatrix d (BilinForm.comp f LinearMap.id a.quotient.toLinearMap) := by
    ext i j
    rw [BilinForm.toMatrix_apply]
    rfl
  have h₂ : (LinearMap.BilinForm.toMatrix d (radicalPhase C P))ᵀ =
      LinearMap.BilinForm.toMatrix d f := by
    ext i j
    rw [Matrix.transpose_apply,BilinForm.toMatrix_apply,BilinForm.toMatrix_apply]
    rfl
  rw [h₁,h₂,BilinForm.toMatrix_comp d d,LinearMap.toMatrix_id,Matrix.transpose_one,one_mul]

theorem velocityMatrix_det :
    |(velocityMatrix a d).det| = |(LinearMap.BilinForm.toMatrix d (radicalPhase C P)).det| *
      a.jacobian := by
  rw [← Matrix.det_transpose,velocityMatrix_transpose,Matrix.det_mul,Matrix.det_transpose,
    LinearMap.det_toMatrix,abs_mul,FlagVelocity.jacobian]

end BMSZ.Theory.WavefrontRow.Incidence.Germs
