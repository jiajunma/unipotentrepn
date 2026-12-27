import CombUnipotent.Analysis.StarClosure
import CombUnipotent.Analysis.StarExactDouble
import CombUnipotent.Analysis.TensorAssoc

/-!
# Hausdorff coinvariants commute with completed tensoring

The input is a presentation of coinvariants on a single factor.
The tensor kernel and openness follow before exchanging the two groups.
-/

noncomputable section
namespace BMSZ.Analysis.StarExact
open CompletedTensor

variable {E F U V G H : Type*}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  {a : H → F →L[ℂ] F} {b : G → F →L[ℂ] F} {p : F →L[ℂ] U}
  {r : G → U →L[ℂ] U}

section
variable [ContinuousConstSMul ℂ F]

theorem Stage.invariant (d : Stage a b p r) (h : H) (x : F) : p (a h x) = p x := by
  have hv : a h x - x ∈ relations a :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨h,x,rfl⟩)
  have he : p (a h x - x) = 0 := LinearMap.mem_ker.mp (d.ker.symm ▸ hv)
  rwa [map_sub,sub_eq_zero] at he

/-- A change of the common tensor presentation on the input side. -/
theorem Stage.precompose [ContinuousConstSMul ℂ E] (d : Stage a b p r) (e : E ≃L[ℂ] F)
    {a' : H → E →L[ℂ] E} {b' : G → E →L[ℂ] E}
    (ha : ∀ h x, e (a' h x) = a h (e x)) (hb : ∀ g x, e (b' g x) = b g (e x)) :
    Stage a' b' (p.comp e.toContinuousLinearMap) r := by
  refine ⟨d.onto.comp e.surjective,d.opens.comp e.isOpenMap,?_,?_⟩
  · have he (h : H) (x : F) : e.symm (a h x) = a' h (e.symm x) := by
      apply e.injective
      rw [e.apply_symm_apply,ha,e.apply_symm_apply]
    ext x
    change e x ∈ p.toLinearMap.ker ↔ _
    rw [d.ker]
    constructor
    · intro hx
      have h' : e.symm (e x) ∈ relations a' :=
        map_relations (a := a) (b := a') e.symm.toContinuousLinearMap he hx
      rwa [e.symm_apply_apply] at h'
    · exact fun hx ↦ map_relations (a := a') (b := a) e.toContinuousLinearMap ha hx
  · intro g x
    change p (e (b' g x)) = r g (p (e x))
    rw [hb,d.intertwines]

theorem Stage.postcompose [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousConstSMul ℂ V]
    (d : Stage a b p r) (e : U ≃L[ℂ] V) {r' : G → V →L[ℂ] V}
    (hr : ∀ g x, e (r g x) = r' g (e x)) :
    Stage a b (e.toContinuousLinearMap.comp p) r' := by
  refine ⟨e.surjective.comp d.onto,e.isOpenMap.comp d.opens,?_,?_⟩
  · rw [← d.ker]
    ext x
    change e (p x) = 0 ↔ p x = 0
    exact map_eq_zero_iff e e.injective
  · intro g x
    change e (p (b g x)) = r' g (e (p x))
    rw [d.intertwines,hr]

end

variable [IsTopologicalAddGroup U] [ContinuousConstSMul ℂ U]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F]
  [FirstCountableTopology E] [FirstCountableTopology F]

/-- The second factor carries the entire group action being divided out. -/
theorem Stage.tensor (d : Stage a b p r) (π : G → E →L[ℂ] E) :
    Stage (fun h ↦ map (ContinuousLinearMap.id ℂ E) (a h)) (fun g ↦ map (π g) (b g))
      (map (ContinuousLinearMap.id ℂ E) p) (fun g ↦ map (π g) (r g)) := by
  let e := ContinuousLinearMap.id ℂ E
  let q := map e p
  let β := fun h ↦ map e (a h)
  obtain ⟨ho,hs⟩ := map_open_surjective e p Function.surjective_id d.onto
    (fun s h ↦ by simpa [e]) d.opens
  refine ⟨hs,ho,?_,?_⟩
  · change q.toLinearMap.ker = relations β
    apply le_antisymm
    · let N := relations a
      let i : N →L[ℂ] F := N.subtypeL
      have he : p.ker = i.range := d.ker.trans (Submodule.range_subtype N).symm
      have hk : q.toLinearMap.ker = (map e i).range.topologicalClosure :=
        StarClosure.tensor_kernel i p d.onto d.opens he
      rw [hk]
      apply Submodule.topologicalClosure_minimal _ _ (relations_closed _)
      rintro _ ⟨x,rfl⟩
      refine induct (P := fun z ↦ map e i z ∈ relations β) x
        ((relations_closed _).preimage (map e i).continuous) ?_ ?_
      · intro u v
        have hi (h : H) (w : F) : fixedLeft u (a h w) = β h (fixedLeft u w) := by
          simp [β,e]
        have hy : fixedLeft u (v : F) ∈ relations β :=
          map_relations (a := a) (b := β) (fixedLeft u) hi v.prop
        rw [CompletedTensor.map_pure]
        simpa [e,i] using hy
      · intro u v hu hv
        rw [map_add]
        exact (relations β).add_mem hu hv
    · apply relations_le_ker β q.toLinearMap q.isClosed_ker
      intro h x
      have hu : q.comp (β h) = q := by
        refine CompletedTensor.ext _ _ fun u v ↦ ?_
        simp [q,β,e,d.invariant]
      exact DFunLike.congr_fun hu x
  · intro g x
    have hu : q.comp (map (π g) (b g)) = (map (π g) (r g)).comp q := by
      refine CompletedTensor.ext _ _ fun u v ↦ ?_
      simp [q,e,d.intertwines]
    exact DFunLike.congr_fun hu x

end BMSZ.Analysis.StarExact
