import CombUnipotent.Analysis.ThetaMatching

/-!
# The compact finite vectors of two contragredients

The comparison preserves all matrix coefficients against the fixed
source. It is an algebraic isomorphism on the compact finite spaces.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory Measure QuotientDual Symplectic Heisenberg
attribute [local instance] dk_compact dk_count dk_finite dk_open dk_inv dk_right

variable {S A : ClassicalGroup}
  {E V W : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {τ : A.G →* (W →L[ℂ] W)}
  {J : Pairing E V} {J' : Pairing E W}

open StarExact.Decay

variable {d : A.CoverData}
  (b : Contragredient d π σ J) (b' : Contragredient d π τ J')

include b b'

theorem Contragredient.finite_match {v : V} {w : W}
    (he : ∀ x, J x v = J' x w) (hw : FiniteOrbit A.native.K.subtype τ w) :
    FiniteOrbit A.native.K.subtype σ v := by
  let O := fun k : A.native.K ↦ σ k.val v
  let O' := fun k : A.native.K ↦ τ k.val w
  let D := Submodule.span ℂ (Set.range O)
  let D' := Submodule.span ℂ (Set.range O')
  have : FiniteDimensional ℂ D' := hw
  let a := J.flip.comp D.subtype
  let c := J'.flip.comp D'.subtype
  have hm (z : D) : a z ∈ LinearMap.range c := by
    have h : D ≤ (LinearMap.range c).comap J.flip := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,rfl⟩
      refine ⟨⟨O' k,Submodule.subset_span (Set.mem_range_self k)⟩,LinearMap.ext fun x ↦ ?_⟩
      change J' x (τ k.val w) = J x (σ k.val v)
      rw [b'.pairing.adjoint,b.pairing.adjoint,he]
    exact h z.prop
  let t := a.codRestrict (LinearMap.range c) hm
  have ht : Function.Injective t := by
    intro z y h
    have eq : a z = a y := congrArg Subtype.val h
    exact Subtype.ext (b.pairing.ext fun x ↦ LinearMap.congr_fun eq x)
  exact FiniteDimensional.of_injective t ht

theorem Contragredient.compact_equiv :
    ∃! e : finiteSpace A.native.K.subtype σ ≃ₗ[ℂ] finiteSpace A.native.K.subtype τ,
      ∀ x v, J' x (e v).val = J x v.val := by
  let M := finiteSpace A.native.K.subtype σ
  let N := finiteSpace A.native.K.subtype τ
  have ha (v : M) : ∃ w : N, ∀ x, J' x w.val = J x v.val := by
    obtain ⟨w,hw⟩ := b'.match_finite b v.prop
    exact ⟨⟨w,b'.finite_match b hw v.prop⟩,hw⟩
  choose f hf using ha
  let L : M →ₗ[ℂ] N := {
    toFun := f
    map_add' := fun v u ↦ Subtype.ext (b'.pairing.ext fun x ↦ by
      change J' x (f (v+u)).val = J' x ((f v).val + (f u).val)
      rw [hf,map_add,hf,hf,Submodule.coe_add,map_add])
    map_smul' := fun c v ↦ Subtype.ext (b'.pairing.ext fun x ↦ by
      change J' x (f (c • v)).val = J' x (c • (f v).val)
      rw [hf,map_smul,hf,Submodule.coe_smul_of_tower,map_smul]) }
  have hi : Function.Injective L := by
    intro v u e
    apply Subtype.ext
    exact b.pairing.ext fun x ↦ (hf v x).symm.trans
      ((congrArg (fun z : N ↦ J' x z.val) e).trans (hf u x))
  have hs : Function.Surjective L := by
    intro w
    obtain ⟨v,hv⟩ := b.match_finite b' w.prop
    let u : M := ⟨v,b.finite_match b' hv w.prop⟩
    exact ⟨u,Subtype.ext (b'.pairing.ext fun x ↦ (hf u x).trans (hv x))⟩
  refine ⟨LinearEquiv.ofBijective L ⟨hi,hs⟩,fun x v ↦ hf v x,?_⟩
  intro e he
  exact LinearEquiv.ext fun v ↦ Subtype.ext (b'.pairing.ext fun x ↦ (he x v).trans (hf v x).symm)

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
