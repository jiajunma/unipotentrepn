import CombUnipotent.Analysis.TensorAssocGauge

/-!
# A bilinear lift to a completed projective tensor product

Extend a fixed-variable linear map first. The projective seminorm estimate
on all simple tensors then gives joint continuity and extension of the sum.
-/

noncomputable section
namespace BMSZ.Analysis
open UniformSpace
open Projective
open scoped TensorProduct NNReal

variable {E F X : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup X] [Module ℂ X]
  [UniformSpace E] [IsUniformAddGroup E] [UniformContinuousConstSMul ℂ E]
  [TopologicalSpace F]
  [UniformSpace X] [IsUniformAddGroup X] [UniformContinuousConstSMul ℂ X]

/-- Map a tensor with first factor already completed into the completion of X.
The input is a product bound for each continuous seminorm of X. -/
theorem lift_completed_left {ι : Type*} {p : SeminormFamily ℂ X ι} (hp : WithSeminorms p)
    (A : E →ₗ[ℂ] F →ₗ[ℂ] X)
    (h : ∀ s : Index X, ∃ (u : Index E) (v : Index F),
      ∀ x y, s.val (A x y) ≤ u.val x * v.val y) :
    ∃ L : CompletedTensor (Completion E) F →L[ℂ] Completion X,
      ∀ (x : E) (y : F), L (pureTensor (x : Completion E) y) = (A x y : Completion X) := by
  have hc (y : F) : Continuous (A.flip y) := by
    apply hp.continuous_of_continuous_comp
    intro i
    obtain ⟨u,v,hb⟩ := h ⟨p i,hp.continuous_seminorm i⟩
    let c : ℝ≥0 := ⟨v.val y,apply_nonneg _ _⟩
    refine Seminorm.continuous_of_le (q := c • u.val) (continuous_const.mul u.property) ?_
    intro x
    exact (hb x y).trans_eq (mul_comm _ _)
  let L := fun y : F ↦ (⟨A.flip y,hc y⟩ : E →L[ℂ] X).completion
  have he (x : E) (y : F) : L y x = (A x y : Completion X) :=
    ContinuousLinearMap.completion_apply_coe _ _
  let B : Completion E →ₗ[ℂ] F →ₗ[ℂ] Completion X :=
    LinearMap.mk₂ ℂ (fun x y ↦ L y x)
      (fun _ _ y ↦ map_add (L y) _ _) (fun _ _ y ↦ map_smul (L y) _ _)
      (fun x a b ↦ by
        refine Completion.induction_on x (isClosed_eq (L (a + b)).continuous
          ((L a).continuous.add (L b).continuous)) ?_
        intro z
        rw [he,he,he,map_add,Completion.coe_add])
      (fun c x a ↦ by
        refine Completion.induction_on x (isClosed_eq (L (c • a)).continuous
          ((continuous_const_smul c).comp (L a).continuous)) ?_
        intro z
        rw [he,he,map_smul,Completion.coe_smul])
  let D : Projective (Completion E) F →ₗ[ℂ] Completion X := TensorProduct.lift B
  have hd : Continuous D := by
    apply continuous_into_completion hp
    intro r hr
    obtain ⟨u,v,hb⟩ := h ⟨r,hr⟩
    apply Seminorm.continuous_of_le
      (continuous_projective (continuous_completedGauge u.property) v.property)
    apply (tensorGenerators (completedGauge u.property) v.val).le_gauge
    rintro ⟨x,y⟩
    change completedGauge hr (L y x) ≤ completedGauge u.property x * v.val y
    refine Completion.induction_on x
      (isClosed_le ((continuous_completedGauge hr).comp (L y).continuous)
        ((continuous_completedGauge u.property).mul continuous_const)) ?_
    intro z
    rw [he,completedGauge_coe,completedGauge_coe]
    exact hb z y
  let T : Projective (Completion E) F →L[ℂ] Completion X := ⟨D,hd⟩
  refine ⟨T.fromCompletion,fun x y ↦ ?_⟩
  exact (T.fromCompletion_apply_coe (elementary (x : Completion E) y)).trans (he x y)

end BMSZ.Analysis
