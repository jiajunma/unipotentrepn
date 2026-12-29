import CombUnipotent.Howe.DiagonalFlow
import CombUnipotent.Howe.TensorSlice
import CombUnipotent.Analysis.NativeStarSmooth
import CombUnipotent.Analysis.OpenCellCompactTenInstances

/-!
# Smooth moderate growth under a diagonal completed tensor product

Reorder the factors for the first action. Both the compact
seminorms and the weak smoothness statements then reduce to
the action in the second variable.
-/

noncomputable section
namespace BMSZ.Howe.Tensor
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Symplectic.RadialGrowth Analysis.OpenCell Analysis.OpenCell.Closure
open Analysis.CompletedTensor
attribute [local instance] ClassicalGroup.locally CompletedTensor.polynormable
  CompletedTensor.first_countable

variable {G E F : Type} [Group G]
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]

def diagonal (π : G →* (E →L[ℂ] E)) (σ : G →* (F →L[ℂ] F)) :
    G →* (CompletedTensor E F →L[ℂ] CompletedTensor E F) where
  toFun g := CompletedTensor.map (π g) (σ g)
  map_one' := by rw [map_one,map_one]; exact CompletedTensor.map_id
  map_mul' g h := by
    rw [map_mul,map_mul]
    exact CompletedTensor.map_comp (π g) (σ g) (π h) (σ h)

theorem diagonal_pure (π : G →* (E →L[ℂ] E)) (σ : G →* (F →L[ℂ] F))
    (g : G) (x : E) (y : F) :
    diagonal π σ g (pureTensor x y) = pureTensor (π g x) (σ g y) :=
  CompletedTensor.map_pure _ _ _ _

section Maps
variable {U V : Type} [AddCommGroup U] [Module ℂ U] [UniformSpace U]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V]

theorem separate (T : U →L[ℂ] U) (R : V →L[ℂ] V) :
    CompletedTensor.map T R =
      (right U R).comp (swap.comp ((right V T).comp swap)) := by
  apply CompletedTensor.ext
  intro x y
  simp only [ContinuousLinearMap.comp_apply,swap_pure,right_pure,CompletedTensor.map_pure]

theorem right_mul (T R : U →L[ℂ] U) (z : CompletedTensor V U) :
    right V (T*R) z = right V T (right V R z) :=
  DFunLike.congr_fun (CompletedTensor.map_comp (ContinuousLinearMap.id ℂ V) T
    (ContinuousLinearMap.id ℂ V) R) z

end Maps

variable {A : ClassicalGroup} {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (F →L[ℂ] F)}

set_option maxHeartbeats 1000000 in
theorem diagonal_moderate (a : ClassicalGroup.SmoothModerate A π)
    (b : ClassicalGroup.SmoothModerate A σ) :
    ClassicalGroup.SmoothModerate A (diagonal π σ) := by
  have := a.poly
  have := a.count
  have := a.separated
  have := b.poly
  have := b.count
  have := b.separated
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace F := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup F := isUniformAddGroup_of_addCommGroup
  have := a.complete
  have := b.complete
  let L (g) := swap.comp ((right F (π g)).comp (swap (E := E) (F := F)))
  let R (g) := right E (σ g)
  have he (g) : diagonal π σ g = (R g).comp (L g) := separate _ _
  refine ⟨inferInstance,inferInstance,inferInstance,?_,?_,?_,?_⟩
  · rw [IsUniformAddGroup.rightUniformSpace_eq]
    infer_instance
  · intro z
    have hc : ∀ w : CompletedTensor E F, Continuous fun g ↦ R g w :=
      right_continuous b.strong
    have ht : Continuous fun g ↦ L g z := swap.continuous.comp
      (right_continuous a.strong (swap z))
    simp only [he,ContinuousLinearMap.comp_apply]
    exact joint_product (G := A.G) (E := CompletedTensor E F) (T := R) hc (u := fun g ↦ L g z) ht
  · intro p hp
    have ha : Smooth (π ∘ p) := a.smooth p hp
    have hb : Smooth (σ ∘ p) := b.smooth p hp
    have hl : Smooth (L ∘ p) := fun z M ↦ ha.tensor (swap z) (M.comp swap)
    have hr : Smooth (R ∘ p) := hb.tensor
    intro z M
    simp only [he]
    refine product_curve hr hl ?_ ?_ z M
    · intro s t w
      simp only [Function.comp_apply,R,hp.add,map_mul,right_mul]
    intro s t w
    simp only [Function.comp_apply,L,hp.add,map_mul,ContinuousLinearMap.comp_apply,
      swap_swap,right_mul]
  intro p hp
  obtain ⟨n,q,hq,h⟩ := b.growth.right_tensor (fun _ ↦ Real.exp_pos _) E p hp
  obtain ⟨m,r,hr,k⟩ := a.growth.right_tensor (fun _ ↦ Real.exp_pos _) F
    (q.comp (swap (E := F) (F := E)).toLinearMap) (hq.comp swap.continuous)
  refine ⟨n+m,r.comp swap.toLinearMap,hr.comp swap.continuous,fun g z ↦ ?_⟩
  rw [he,ContinuousLinearMap.comp_apply,pow_add,mul_assoc]
  exact (h g (L g z)).trans
    (mul_le_mul_of_nonneg_left (k g (swap z)) (pow_nonneg (Real.exp_pos _).le _))

end BMSZ.Howe.Tensor
