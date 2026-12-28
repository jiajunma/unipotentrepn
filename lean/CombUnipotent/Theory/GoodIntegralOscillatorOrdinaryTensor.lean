import CombUnipotent.Analysis.TensorAssoc

/-! # The tensor unit for a completed lift from the trivial representation -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.Projective Analysis.CompletedTensor
open scoped Classical

namespace OscillatorChoice.Rallis.OrdinaryPair
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [UniformContinuousConstSMul ℂ V] [PolynormableSpace ℂ V] [CompleteSpace V] [T2Space V]

/-- The scalar action on the algebraic tensor is bounded for every
projective seminorm coming from a seminorm of the target. -/
def algebraic : Projective ℂ V →L[ℂ] V := by
  let T : Projective ℂ V →ₗ[ℂ] V := (TensorProduct.lid ℂ V).toLinearMap
  refine ⟨T,?_⟩
  apply (PolynormableSpace.withSeminorms ℂ V).continuous_of_continuous_comp
  intro p
  let q := normSeminorm ℂ ℂ
  have hq : Continuous q := continuous_norm
  refine Seminorm.continuous_of_le (continuous_projective hq p.prop) ?_
  apply (tensorGenerators q p.val).le_gauge
  rintro ⟨z,x⟩
  change p.val (z • x) ≤ ‖z‖ * p.val x
  exact (map_smul_eq_mul p.val z x).le

def multiply : CompletedTensor ℂ V →L[ℂ] V := (algebraic V).fromCompletion

theorem multiply_pure (z : ℂ) (x : V) : multiply V (pureTensor z x) = z • x :=
  (algebraic V).fromCompletion_apply_coe (elementary z x)

def unit : CompletedTensor ℂ V ≃L[ℂ] V where
  toLinearMap := (multiply V).toLinearMap
  invFun := fixedLeft (1 : ℂ)
  left_inv := by
    suffices (fixedLeft (1 : ℂ)).comp (multiply V) = ContinuousLinearMap.id ℂ _ from
      DFunLike.congr_fun this
    apply CompletedTensor.ext
    intro z x
    rw [ContinuousLinearMap.comp_apply,multiply_pure,map_smul,fixedLeft_apply]
    change z • pure 1 x = pure z x
    rw [← LinearMap.smul_apply,← map_smul,smul_eq_mul,mul_one]
  right_inv := by
    intro x
    change multiply V (fixedLeft (1 : ℂ) x) = x
    rw [fixedLeft_apply,multiply_pure,one_smul]
  continuous_toFun := (multiply V).continuous
  continuous_invFun := (fixedLeft (1 : ℂ)).continuous

theorem unit_pure (z : ℂ) (x : V) : unit V (pureTensor z x) = z • x :=
  multiply_pure V z x

end OscillatorChoice.Rallis.OrdinaryPair

end BMSZ.Theory.GoodIntegral
