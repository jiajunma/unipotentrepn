import CombUnipotent.Analysis.SchwartzExterior

/-! # The canonical forward map on the completed tensor product -/

noncomputable section
namespace BMSZ.Analysis.Heisenberg.Kernel
open Real MeasureTheory Topology Filter
open scoped SchwartzMap NNReal

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Projective

def bilinear : 𝓢(X,ℂ) →ₗ[ℂ] 𝓢(Y,ℂ) →ₗ[ℂ] 𝓢(X × Y,ℂ) :=
  LinearMap.mk₂ ℂ exterior
    (by intros; ext; simp [add_mul]) (by intros; ext; simp [mul_assoc])
    (by intros; ext; simp [mul_add]) (by intros; ext; simp [mul_left_comm])

theorem bilinear_bound (k n : ℕ) (u : 𝓢(X,ℂ)) (v : 𝓢(Y,ℂ)) :
    SchwartzMap.seminorm ℂ k n (exterior u v) ≤ (2:ℝ)^n * weight k n u * weight k n v :=
  SchwartzMap.seminorm_le_bound ℂ _ _ _ (mul_nonneg
    (mul_nonneg (by positivity) (apply_nonneg _ _)) (apply_nonneg _ _)) (exterior_bound u v k n)

def onProjective : Projective 𝓢(X,ℂ) 𝓢(Y,ℂ) →L[ℂ] 𝓢(X × Y,ℂ) where
  toLinearMap := TensorProduct.lift bilinear
  cont := by
    apply (schwartz_withSeminorms ℂ (X × Y) ℂ).continuous_of_continuous_comp
    rintro ⟨k,n⟩
    let p := ((2:ℝ≥0)^n) • weight (X := X) k n
    have hp : Continuous p := continuous_const.mul (weight_cont k n)
    refine Seminorm.continuous_of_le (continuous_projective hp (weight_cont k n)) ?_
    apply (tensorGenerators p (weight k n)).le_gauge
    rintro ⟨x,y⟩
    change SchwartzMap.seminorm ℂ k n (exterior x y) ≤ p x * weight k n y
    simpa only [p,smul_apply,NNReal.smul_def,smul_eq_mul,NNReal.coe_pow,NNReal.coe_ofNat]
      using bilinear_bound k n x y

local instance : UniformContinuousConstSMul ℂ 𝓢(X,ℂ) :=
  ⟨fun c ↦ (c • ContinuousLinearMap.id ℂ 𝓢(X,ℂ)).uniformContinuous⟩

def expand : CompletedTensor 𝓢(X,ℂ) 𝓢(Y,ℂ) →L[ℂ] 𝓢(X × Y,ℂ) :=
  onProjective.fromCompletion

@[simp] theorem expand_pure (u : 𝓢(X,ℂ)) (v : 𝓢(Y,ℂ)) :
    expand (pureTensor u v) = exterior u v :=
  onProjective.fromCompletion_apply_coe (elementary u v)

def exteriorLeft (v : 𝓢(Y,ℂ)) : 𝓢(X,ℂ) →L[ℂ] 𝓢(X × Y,ℂ) where
  toLinearMap := bilinear.flip v
  cont := by
    apply (schwartz_withSeminorms ℂ (X × Y) ℂ).continuous_of_continuous_comp
    rintro ⟨k,n⟩
    let c : ℝ≥0 := ⟨2^n * weight k n v, mul_nonneg (by positivity) (apply_nonneg _ _)⟩
    refine Seminorm.continuous_of_le (q := c • weight k n)
      (continuous_const.mul (weight_cont k n)) (fun x ↦ ?_)
    exact (bilinear_bound k n x v).trans_eq (mul_right_comm _ _ _)

end BMSZ.Analysis.Heisenberg.Kernel
