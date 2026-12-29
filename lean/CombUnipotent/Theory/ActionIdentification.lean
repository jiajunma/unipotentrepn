import CombUnipotent.Theory.Continuous

/-! # Equivariant identifications and transport of simplicity -/

noncomputable section

namespace BMSZ.Theory
open Topology

namespace Action
variable {G : Type} [Group G]

/-- A topological, equivariant identification. -/
structure Match (Y X : Action G) where
  f : Y.V →L[ℂ] X.V
  intertwines : Y.Intertwines X f
  top : IsEmbedding f
  onto : Function.Surjective f

end Action

namespace TypeAPacket

variable {G : Type} [Group G] {X Y Z : Action G}

theorem matched_simple (m : Action.Match X Y) (hx : X.Simple) : Y.Simple := by
  have := hx.1
  refine ⟨m.top.injective.nontrivial,?_⟩
  intro W hc hw
  let U := W.comap m.f.toLinearMap
  have hu : IsClosed (U : Set X.V) := hc.preimage m.f.continuous
  have hg (g : G) (x : X.V) (h : x ∈ U) : X.act g x ∈ U := by
    change m.f (X.act g x) ∈ W
    rw [m.intertwines]
    exact hw _ _ h
  rcases hx.2 U hu hg with h|h
  · left
    apply (Submodule.eq_bot_iff W).mpr
    intro v hv
    obtain ⟨x,rfl⟩ := m.onto v
    rw [(Submodule.eq_bot_iff U).mp h _ hv,map_zero]
  · right
    apply Submodule.eq_top_iff'.mpr
    intro v
    obtain ⟨x,rfl⟩ := m.onto v
    exact Submodule.eq_top_iff'.mp h x

def inverse (m : Action.Match X Y) : Action.Match Y X := by
  let e := LinearEquiv.ofBijective m.f.toLinearMap ⟨m.top.injective,m.onto⟩
  have hc : Continuous e.symm := by
    rw [m.top.continuous_iff]
    change Continuous (e ∘ e.symm)
    simp only [Function.comp_def,e.apply_symm_apply]
    exact continuous_id
  let k : Y.V ≃L[ℂ] X.V := ⟨e.symm,hc,m.f.continuous⟩
  refine ⟨k.toContinuousLinearMap,?_,k.toHomeomorph.isEmbedding,k.surjective⟩
  intro g x
  apply e.injective
  change e (e.symm (Y.act g x)) = m.f (X.act g (e.symm x))
  rw [e.apply_symm_apply,m.intertwines]
  exact congrArg (Y.act g) (e.apply_symm_apply x).symm

def compose (m : Action.Match X Y) (n : Action.Match Y Z) : Action.Match X Z where
  f := n.f.comp m.f
  intertwines := by
    intro g x
    rw [ContinuousLinearMap.comp_apply,m.intertwines,n.intertwines]
    rfl
  top := n.top.comp m.top
  onto := n.onto.comp m.onto

end TypeAPacket

end BMSZ.Theory
