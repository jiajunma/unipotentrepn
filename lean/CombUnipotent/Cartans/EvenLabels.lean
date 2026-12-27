import CombUnipotent.Cartans.EvenTransport

/-! # The rank and signature map on the unoriented orbits -/

noncomputable section

namespace BMSZ.Counting.CartanD
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

variable {T A B G : Type} {s r t u c d l p q b g : ℕ}

/-- The shape specifies the real Cartan before choosing an orientation. -/
@[ext] structure Shape (p q : ℕ) where
  pairs : ℕ
  split : ℕ
  s : ℕ
  r : ℕ
  pos : 2*pairs + split + 2*r = p
  neg : 2*pairs + split + 2*s = q

abbrev Shape.axes (x : Shape p q) := Space (Fin x.pairs) (Fin x.split) (x.s+x.r)

/-- Integral pairs and two ordinary split colours, half-integral pairs
and split slots, and the two types of compact planes. -/
@[ext] structure Label (b g p q : ℕ) where
  t : ℕ
  u : ℕ
  c : ℕ
  d : ℕ
  l : ℕ
  s : ℕ
  r : ℕ
  bad : 2*u+l = b
  good : 2*t+c+d+(s+r) = g
  pos : 2*(t+u)+(c+d+l)+2*r = p
  neg : 2*(t+u)+(c+d+l)+2*s = q

def Label.shape (z : Label b g p q) : Shape p q :=
  ⟨z.t+z.u,z.c+z.d+z.l,z.s,z.r,z.pos,z.neg⟩

def Label.plain (z : Label b g p q) : CartanSp.Label false b g :=
  ⟨z.t,z.u,z.c,z.d,z.l,z.s+z.r,z.bad,z.good⟩

instance : Finite (Label b g p q) := by
  let f (z : Label b g p q) : CartanSp.Label false b g × Fin (g+1) :=
    (z.plain,⟨z.s,by have := z.good; omega⟩)
  refine Finite.of_injective f ?_
  intro x y h
  have he : x.plain = y.plain := congrArg Prod.fst h
  have hs : x.s = y.s := congrArg (fun z ↦ z.2.val) h
  have hk : x.s+x.r = y.s+y.r := congrArg CartanSp.Label.k he
  exact Label.ext (congrArg CartanSp.Label.t he) (congrArg CartanSp.Label.u he)
    (congrArg CartanSp.Label.c he) (congrArg CartanSp.Label.d he)
    (congrArg CartanSp.Label.l he) hs (by omega)

variable [Fintype B] [Fintype G]

abbrev Entry (B G : Type) [Fintype B] [Fintype G] (p q : ℕ) :=
  Label (Fintype.card B) (Fintype.card G) p q

variable {x : Shape p q} {e : B ⊕ G ≃ x.axes}

namespace Packet

def entry (x : Shape p q) {e : B ⊕ G ≃ x.axes} (v : Packet x.s x.r e) : Entry B G p q := by
  have hp := v.data.complex_count
  have ha := v.data.split_count
  rw [Fintype.card_fin] at hp ha
  exact ⟨v.data.t₁,v.data.t₂,v.data.c,v.data.d,v.data.a',x.s,x.r,
    v.raw.sizes.1,v.raw.sizes.2,by rw [hp,ha,x.pos],by rw [hp,ha,x.neg]⟩

theorem shape_entry (v : Packet x.s x.r e) : (v.entry x).shape = x := by
  apply Shape.ext
  · exact v.data.complex_count.trans (Fintype.card_fin _)
  · exact v.data.split_count.trans (Fintype.card_fin _)
  · rfl
  · rfl

theorem same_entry (v z : Packet x.s x.r e) :
    v.entry x = z.entry x ↔ ∃ u : Cross B G, u • v.point = z.point := by
  rw [same]
  have he : v.entry x = z.entry x ↔ v.raw.entry = z.raw.entry := by
    refine ⟨fun h ↦ congrArg Label.plain h,fun h ↦ ?_⟩
    exact Label.ext (congrArg CartanSp.Label.t h) (congrArg CartanSp.Label.u h)
      (congrArg CartanSp.Label.c h) (congrArg CartanSp.Label.d h)
      (congrArg CartanSp.Label.l h) rfl rfl
  rw [he,ParameterFrame.same_entry,ParameterFrame.same]
  exact ⟨fun ⟨w,h⟩ ↦ ⟨((w.1,1),1),h⟩,fun ⟨w,h⟩ ↦ ⟨(w.1.1,1),h⟩⟩

def pointEntry (x : Shape p q) {e : B ⊕ G ≃ x.axes} : Point x.s x.r e → Entry B G p q :=
  Quotient.lift (entry x) fun v z h ↦ (same_entry v z).mpr
    ⟨1,(one_smul _ _).trans (Quotient.sound h)⟩

theorem pointEntry_iff (v z : Point x.s x.r e) :
    pointEntry x v = pointEntry x z ↔ ∃ u : Cross B G, u • z = v := by
  rcases v with ⟨v⟩
  rcases z with ⟨z⟩
  exact eq_comm.trans (same_entry z v)

def orbitEntry (x : Shape p q) {e : B ⊕ G ≃ x.axes} :
    MulAction.orbitRel.Quotient (Cross B G) (Point x.s x.r e) → Entry B G p q :=
  Quotient.lift (pointEntry x) fun v z ↦ (pointEntry_iff v z).mpr

theorem orbitEntry_injective :
    Function.Injective (orbitEntry x (e := e)) := by
  rintro ⟨v⟩ ⟨z⟩ h
  exact Quotient.sound ((pointEntry_iff v z).mp h)

end Packet

end BMSZ.Counting.CartanD
