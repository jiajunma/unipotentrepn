import CombUnipotent.Howe.SmoothScope

/-!
# Uniqueness of the maximal kernel on open quotients

Pulling back a maximal proper closed invariant subspace along an
open equivariant surjection gives such a subspace. Thus every
quotient of an object with the Howe property inherits that property,
also for a twisted action.
-/

noncomputable section
namespace BMSZ.Howe.SmoothTower
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory Theory.GoodTower Theory.InducedUnitary
open scoped Classical


variable {G : Type} [Group G] {X Y : Action G}
  {f : X.V →L[ℂ] Y.V} (he : X.Intertwines Y f)
  (hs : Function.Surjective f) (ho : IsOpenMap f)

def pull (he : X.Intertwines Y f) (N : Invariant (operators Y)) : Invariant (operators X) :=
  ⟨N.val.comap f.toLinearMap,N.prop.1.preimage f.continuous,fun g x hx ↦ by
    change f (X.act g x) ∈ N.val
    rw [he]
    exact N.prop.2 g _ hx⟩

include hs ho in
theorem pull_maximal {N : Invariant (operators Y)} (h : MaximalIn (whole (operators Y)) N) :
    MaximalIn (whole (operators X)) (pull he N) := by
  constructor
  · apply proper_iff.mpr
    intro e
    apply proper_iff.mp h.1
    apply Submodule.eq_top_iff'.mpr
    intro y
    obtain ⟨x,rfl⟩ := hs y
    exact Submodule.eq_top_iff'.mp e x
  intro U hu hp
  let V := U.val.map f.toLinearMap
  have back (x : X.V) : f x ∈ V ↔ x ∈ U.val := by
    refine ⟨?_,fun hx ↦ ⟨x,hx,rfl⟩⟩
    rintro ⟨v,hv,hx⟩
    have t : x-v ∈ (pull he N).val := by
      change f (x-v) ∈ N.val
      rw [map_sub,show f v = f x from hx,sub_self]
      exact N.val.zero_mem
    exact (sub_add_cancel x v) ▸ U.val.add_mem (hu t) hv
  have hc : IsClosed (V : Set Y.V) := by
    apply (ho.isQuotientMap f.continuous hs).isClosed_preimage.mp
    rw [show f ⁻¹' (V : Set Y.V) = (U.val : Set X.V) from Set.ext back]
    exact U.prop.1
  let W : Invariant (operators Y) := ⟨V,hc,by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨X.act g x,U.prop.2 g x hx,he g x⟩⟩
  have e : W = N := by
    apply h.2
    · intro y hy
      obtain ⟨x,rfl⟩ := hs y
      exact (back x).mpr (hu hy)
    apply proper_iff.mpr
    intro e
    apply proper_iff.mp hp
    exact Submodule.eq_top_iff'.mpr (fun x ↦ (back x).mp (Submodule.eq_top_iff'.mp e _))
  apply le_antisymm _ hu
  intro x hx
  change f x ∈ N.val
  rw [← e]
  exact (back x).mpr hx

theorem howe_quotient (h : Analysis.SectionTen.InductionStep.Howe (operators X))
    (q : X.Quotient Y) : Analysis.SectionTen.InductionStep.Howe (operators Y) := by
  obtain ⟨q,hq,hs,ho⟩ := q
  intro M N hm hn
  have e := h _ _ (pull_maximal hq hs ho hm) (pull_maximal hq hs ho hn)
  apply Subtype.ext
  apply Submodule.ext
  intro y
  obtain ⟨x,rfl⟩ := hs y
  change x ∈ (pull hq M).val ↔ x ∈ (pull hq N).val
  rw [e]

end BMSZ.Howe.SmoothTower
