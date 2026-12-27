import CombUnipotent.Analysis.PositiveReal
import CombUnipotent.Analysis.TensorQuotientMap

/-!
# Conjugate-linear maps on completed projective tensor products

Both factors use complex conjugation. Every continuous seminorm pulls
back to a continuous complex seminorm, so the tensor map extends to
the separated completions and preserves density of ranges.
-/

noncomputable section
namespace BMSZ.Analysis

variable {E F U V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  (J : E →L⋆[ℂ] U) (K : F →L⋆[ℂ] V)

namespace Projective

def conjOp : Projective E F →L⋆[ℂ] Projective U V :=
  let L : Projective E F →ₗ⋆[ℂ] Projective U V := TensorProduct.map J.toLinearMap K.toLinearMap
  ⟨L,by
    apply topology.continuous_of_continuous_comp L
    rintro ⟨p,q⟩
    let r := p.val.comp J.toLinearMap
    let s := q.val.comp K.toLinearMap
    have hr : Continuous r := p.prop.comp J.continuous
    have hs : Continuous s := q.prop.comp K.continuous
    refine Seminorm.continuous_of_le (continuous_projective hr hs) ?_
    apply le_gauge
    exact fun x y ↦ projective_tmul p.val q.val (J x) (K y)⟩

end Projective

namespace CompletedTensor

def conjMap : CompletedTensor E F →L⋆[ℂ] CompletedTensor U V :=
  (Projective.conjOp J K).completion

@[simp] theorem conjMap_pure (x y) :
    conjMap J K (pureTensor x y) = pureTensor (J x) (K y) :=
  ContinuousLinearMap.completion_apply_coe (Projective.conjOp J K) (Projective.elementary x y)

theorem conjMap_dense [IsTopologicalAddGroup U] [IsTopologicalAddGroup V]
    (hJ : DenseRange J) (hK : DenseRange K) : DenseRange (conjMap J K) := by
  let R := (conjMap J K).toLinearMap.range
  intro z
  refine induct (P := fun x ↦ x ∈ R.topologicalClosure) z R.isClosed_topologicalClosure ?_
    (fun x y hx hy ↦ R.topologicalClosure.add_mem hx hy)
  intro u v
  refine (hJ.prodMap hK).induction_on
    (p := fun z ↦ pureTensor z.1 z.2 ∈ R.topologicalClosure) (u,v)
    (R.isClosed_topologicalClosure.preimage continuous_pureTensor) ?_
  intro a
  exact R.le_topologicalClosure ⟨pureTensor a.1 a.2,conjMap_pure J K a.1 a.2⟩

theorem conjMap_intertwine (A : F →L[ℂ] F) (B : V →L[ℂ] V)
    (h : ∀ y, K (A y) = B (K y)) (z : CompletedTensor E F) :
    conjMap J K (map (ContinuousLinearMap.id ℂ E) A z) =
      map (ContinuousLinearMap.id ℂ U) B (conjMap J K z) := by
  refine induct z (isClosed_eq
    ((conjMap J K).continuous.comp (map (ContinuousLinearMap.id ℂ E) A).continuous)
    ((map (ContinuousLinearMap.id ℂ U) B).continuous.comp (conjMap J K).continuous)) ?_ ?_
  · intro x y
    simp [h]
  · intro x y hx hy
    simp only [Function.comp_apply] at hx hy ⊢
    rw [map_add,map_add,map_add,map_add,hx,hy]

end CompletedTensor
end BMSZ.Analysis
