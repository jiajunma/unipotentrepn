import CombUnipotent.Analysis.TensorQuotientMap

/-!
# Descending a functional through a completed projective tensor

Factor algebraically using an arbitrary linear section. The projective
map of the open quotient is open before completion. This proves
continuity independently of the section and permits the extension.
-/

noncomputable section
namespace BMSZ.Analysis.CompletedTensor
open Projective UniformSpace

variable {E F W : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  (q : E →L[ℂ] F) (L : CompletedTensor E W →L[ℂ] ℂ)
  (hs : Function.Surjective q) (hk : ∀ x, q x = 0 → ∀ u, L (pureTensor x u) = 0)
include hs hk

theorem descend_algebraic :
    ∃ T : Projective F W →ₗ[ℂ] ℂ, ∀ z : Projective E W,
      T (op q (ContinuousLinearMap.id ℂ W) z) = L z := by
  obtain ⟨s,h⟩ := q.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have hr (y) : q (s y) = y := DFunLike.congr_fun h y
  let r : Projective F W →ₗ[ℂ] Projective E W := TensorProduct.map s LinearMap.id
  let t : Projective E W →L[ℂ] ℂ := L.comp Completion.toComplL
  refine ⟨t.toLinearMap.comp r,fun z ↦ ?_⟩
  change (t.toLinearMap.comp r) (op q (ContinuousLinearMap.id ℂ W) z) = t z
  induction z using Projective.induct with
  | h x u =>
    change L (pureTensor (s (q x)) u) = L (pureTensor x u)
    have hz := hk (s (q x) - x) (by rw [map_sub,hr,sub_self]) u
    change L (pure (s (q x) - x) u) = 0 at hz
    rw [map_sub,LinearMap.sub_apply,map_sub,sub_eq_zero] at hz
    exact hz
  | ha a b ha hb => rw [map_add,map_add,map_add,ha,hb]

theorem descend_left [IsTopologicalAddGroup E] [IsTopologicalAddGroup F] [IsTopologicalAddGroup W]
    [PolynormableSpace ℂ E] [PolynormableSpace ℂ W] [ContinuousConstSMul ℂ F]
    (ho : IsOpenMap q) :
    ∃ U : CompletedTensor F W →L[ℂ] ℂ, ∀ z, U (map q (ContinuousLinearMap.id ℂ W) z) = L z := by
  let i := ContinuousLinearMap.id ℂ W
  obtain ⟨r,hr⟩ := descend_algebraic q L hs hk
  have hp : IsOpenMap (op q i) :=
    op_open q i hs Function.surjective_id ho IsOpenMap.id
  have hc : Continuous r :=
    (hp.isQuotientMap (op q i).continuous (op_surjective q i hs Function.surjective_id)).continuous_iff.mpr
      (by rw [show r ∘ op q i = fun z : Projective E W ↦ L z from funext hr]; exact
        L.continuous.comp (Completion.continuous_coe _))
  let T : Projective F W →L[ℂ] ℂ := ⟨r,hc⟩
  have he : T.fromCompletion.comp (map q i) = L := by
    apply ext
    intro x y
    rw [ContinuousLinearMap.comp_apply,map_pure]
    exact (T.fromCompletion_apply_coe (elementary (q x) (i y))).trans (hr (elementary x y))
  exact ⟨T.fromCompletion,fun z ↦ DFunLike.congr_fun he z⟩

end BMSZ.Analysis.CompletedTensor
