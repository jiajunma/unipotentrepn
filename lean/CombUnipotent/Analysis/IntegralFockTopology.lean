import CombUnipotent.Analysis.IntegralFockEnd

/-! # Compact matrix topology for averaging without a prescribed Lie-group model -/

noncomputable section
namespace BMSZ.ClassicalSpace
open Module Analysis.SectionTen.Moment Analysis.Polar.Conjugacy

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (C : ClassicalSpace V)

theorem compact_topology :
    ∃ (_ : TopologicalSpace C.compactGroup), IsTopologicalGroup C.compactGroup ∧
      CompactSpace C.compactGroup ∧ T2Space C.compactGroup ∧
      ∀ φ : Module.Dual ℂ (Module.End ℂ V), Continuous fun k : C.compactGroup ↦ φ k.val.toLinearMap := by
  let _ : NormedAddCommGroup V := C.polarInner.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ V := InnerProductSpace.ofCore C.polarInner.toCore
  let e : Module.End ℂ V ≃ₗ[ℂ] (V →L[ℂ] V) := LinearMap.toContinuousLinearMap
  let f : C.compactGroup → V →L[ℂ] V := fun k ↦ e k.val.toLinearMap
  let _ := TopologicalSpace.induced f inferInstance
  have he : Topology.IsEmbedding f :=
    ⟨.induced f,fun _ _ h ↦ Subtype.ext (LinearEquiv.toLinearMap_injective (e.injective h))⟩
  have hm : ContinuousMul C.compactGroup :=
    ⟨he.continuous_iff.mpr ((he.continuous.comp continuous_fst).clm_comp
      (he.continuous.comp continuous_snd))⟩
  have hv : ContinuousInv C.compactGroup := by
    constructor
    apply he.continuous_iff.mpr
    let u := (e.toLinearMap.comp (C.bilAdjoint C)).comp e.symm.toLinearMap
    have hu : f ∘ Inv.inv = u ∘ f := by
      funext k
      apply e.injective.eq_iff.mpr
      change (k.val⁻¹).toLinearMap = C.bilAdjoint C (e.symm (e k.val.toLinearMap))
      rw [e.symm_apply_apply]
      apply C.bilAdjoint_unique
      intro x y
      obtain ⟨w,rfl⟩ := k.val.surjective y
      change C.B (k.val x) (k.val w) = C.B x (k.val.symm (k.val w))
      rw [k.property.1.1,LinearEquiv.symm_apply_apply]
    rw [hu]
    exact u.continuous_of_finiteDimensional.comp he.continuous
  refine ⟨inferInstance,@IsTopologicalGroup.mk _ _ _ hm hv,?_,he.t2Space,fun φ ↦ ?_⟩
  · constructor
    rw [he.isCompact_iff,Set.image_univ]
    have hB (x y : V) : Continuous fun A : V →L[ℂ] V ↦ C.B (A x) (A y) := by
      let l : V →ₗ[ℂ] V →L[ℂ] ℂ := LinearMap.toContinuousLinearMap.toLinearMap.comp C.B
      exact (l.continuous_of_finiteDimensional.comp
        (continuous_id.clm_apply (continuous_const (y := x)))).clm_apply
          (continuous_id.clm_apply continuous_const)
    have hh (x y : V) : Continuous fun A : V →L[ℂ] V ↦ C.h (A x) (A y) :=
      (continuous_id.clm_apply (continuous_const (y := y))).inner
        (continuous_id.clm_apply (continuous_const (y := x)))
    have hl (x : V) : Continuous fun A : V →L[ℂ] V ↦ C.L (A x) :=
      C.L.continuous_of_finiteDimensional.comp (continuous_id.clm_apply continuous_const)
    have hr : Set.range f =
        (⋂ x, ⋂ y, {A : V →L[ℂ] V | C.B (A x) (A y) = C.B x y}) ∩
        (⋂ x, ⋂ y, {A : V →L[ℂ] V | C.h (A x) (A y) = C.h x y}) ∩
        (⋂ x, {A : V →L[ℂ] V | C.L (A x) = A (C.L x)}) := by
      ext A
      simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k,rfl⟩
        exact ⟨⟨k.property.1.1,(C.mem_compactGroup.mp k.property).2⟩,k.property.2⟩
      rintro ⟨⟨hb,hu⟩,hg⟩
      have hi : Function.Injective A.toLinearMap := by
        intro x y h
        change A x = A y at h
        exact h_ext C fun w ↦ by rw [← hu x w,← hu y w,h]
      let g := LinearEquiv.ofBijective A.toLinearMap ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
      exact ⟨⟨g,compact_of_unitary (g := g) (C := C) ⟨hb,hg⟩ hu⟩,rfl⟩
    have hb := @isCompact_closedBall _ _ (FiniteDimensional.proper ℂ (V →L[ℂ] V)) 0 1
    refine hb.of_isClosed_subset ?_ ?_
    · rw [hr]
      exact ((isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
        isClosed_eq (hB x y) continuous_const).inter (isClosed_iInter fun x ↦
        isClosed_iInter fun y ↦ isClosed_eq (hh x y) continuous_const)).inter
        (isClosed_iInter fun x ↦ isClosed_eq (hl x) (continuous_id.clm_apply continuous_const))
    rintro _ ⟨k,rfl⟩
    refine (mem_closedBall_zero_iff (a := f k) (r := 1)).mpr ?_
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul,norm_eq_sqrt_re_inner (𝕜 := ℂ),norm_eq_sqrt_re_inner (𝕜 := ℂ) x]
    exact le_of_eq (congrArg (fun z : ℂ ↦ Real.sqrt z.re)
      ((C.mem_compactGroup.mp k.property).2 x x))
  · exact (φ.comp e.symm.toLinearMap).continuous_of_finiteDimensional.comp he.continuous

end BMSZ.ClassicalSpace
