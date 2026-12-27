import CombUnipotent.Theory.TypeAPacketPoint
import CombUnipotent.Theory.ReductionSeries
import CombUnipotent.Theory.MainTheorem

/-! # Transporting (2.2) on smooth models to arbitrary representatives -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open GoodUnitary.Fair (Occurs)
open UnitaryLift

variable {G α : Type} [Group G] {F : Frame G} {k : Deck G}
  {X Y : Action G} {xs : DualPart} {P : α → Action G}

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

theorem matched_deck (m : Action.Match X Y) (hk : k.Genuine X) : k.Genuine Y := by
  intro g hg v
  obtain ⟨x,rfl⟩ := m.onto v
  rw [← m.intertwines,hk g hg,map_smul]

theorem matched_ideal (m : Action.Match X Y) (q : F.Regular X) (r : F.Regular Y) :
    Annihilator.ideal q.d = Annihilator.ideal r.d := by
  ext a
  rw [Annihilator.mem,Annihilator.mem]
  constructor
  · intro h v
    obtain ⟨x,rfl⟩ := m.onto v
    rw [← q.intertwined r m.f m.intertwines,h,map_zero]
  · intro h x
    apply m.top.injective
    rw [q.intertwined r m.f m.intertwines,h,map_zero]

theorem matched_unitary (m : Action.Match X Y) (hs : X.Simple) (h : Unitarizable Y) :
    Unitarizable X := by
  have h' : Occurs X Y := by
    refine ⟨m.f,m.intertwines,?_⟩
    intro he
    obtain ⟨x,y,hne⟩ := hs.1
    exact hne (m.top.injective (by rw [he]; rfl))
  exact h'.unitarizable hs h

namespace Frame

theorem Special.transfer (h : F.Special k xs X) (d : F.Differentiated)
    (hy : Y ∈ F.cw) (m : Action.Match X Y) : F.Special k xs Y := by
  obtain ⟨q,_⟩ := h.2
  obtain ⟨r⟩ := d _ hy
  have hs := matched_simple m h.1.2.2
  refine ⟨⟨hy,matched_deck m h.1.2.1,hs⟩,(r.equal_iff xs hs.1).mpr ?_⟩
  rw [← matched_ideal m q r]
  exact (q.equal_iff xs h.1.2.2.1).mp h.2

def paper (F : Frame G) (k : Deck G) (xs : DualPart) (P : α → Action G) : UnipotentPacket where
  G := G
  U := F.Packet k xs P
  rep x := P x.val

/-- A choice of representatives of ordinary CW irreducibles.
Neither the group cover condition nor a nilpotent orbit enters here. -/
structure Atlas (F : Frame G) (P : α → Action G) : Prop where
  complete : ∀ X ∈ F.cw, X.Simple → ∃ i, P i ∈ F.cw ∧ Nonempty (Action.Match X (P i))
  separate : ∀ i j, P i ∈ F.cw → P j ∈ F.cw → (P i).Simple → (P j).Simple →
    Nonempty (Action.Match (P i) (P j)) → i = j

namespace Atlas
variable (c : F.Atlas P) (d : F.Differentiated)
include c d

theorem realizes (h : F.Special k xs X) :
    ∃ x : F.Packet k xs P, Nonempty (Action.Match X (P x.val)) := by
  obtain ⟨i,hi,⟨m⟩⟩ := c.complete X h.1.1 h.1.2.2
  exact ⟨⟨i,h.transfer d hi m⟩,⟨m⟩⟩

theorem unitarizable (h : F.Special k xs X)
    (hu : ∀ x : F.Packet k xs P, Unitarizable (P x.val)) : Unitarizable X := by
  obtain ⟨x,⟨m⟩⟩ := c.realizes d h
  exact matched_unitary m h.1.2.2 (hu x)

end Atlas
end Frame

end BMSZ.Theory.TypeAPacket
