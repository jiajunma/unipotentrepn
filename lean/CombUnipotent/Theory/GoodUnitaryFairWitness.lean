import CombUnipotent.Theory.GoodUnitaryFairEnumeration

/-! # A sufficient geometric input without assuming packet membership -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Covariant UnitaryLift

theorem Occurs.source {H : Type} [Group H] {X Y : Action H} (h : Occurs X Y) :
    Nontrivial X.V := by
  obtain ⟨f,_,hn⟩ := h
  by_contra! hz
  apply hn
  ext v
  rw [Subsingleton.elim v 0,map_zero]
  rfl

theorem support_of_single {c : SYD → ℕ} {E : SYD} (h : Single c E) : Support c E := by
  intro T
  refine ⟨fun ht ↦ (h.1 T ht).1,?_⟩
  rintro rfl
  rw [h.2]
  decide

variable {D : Data} {S : Coordinates D.M} {F : Derived} (t : PUP)

/-- With either ordinary irreducibility and the support, or just a
rank bound, the remaining conclusions follow from primitive-ideal
theory and a nonzero intertwining map. -/
structure Witness (D : Data) (S : Coordinates D.M) (F : Derived) (t : PUP)
    (o : Labels t) (x : D.M.R) : Prop where
  member : x ∈ D.cw t.group
  central : D.central t.group
    (translate t.group.1.toNat
      ((ordered t o).infinitesimal ((ordered t o).weight t.group.1))) x
  bound : D.bounded t.group t.shape.colLens x
  geometric :
    ((D.M.rep t.group x).Simple ∧ Support (D.cycle t.group t.shape.colLens x) o.val.val) ∨
    AtMost (D.cycle t.group t.shape.colLens x) o.val.val
  realizes : Occurs (D.M.rep t.group x) (Column (D := D) S F t o)

theorem byColumns (hp : D.PrimitiveInput)
    (h : ∀ o, ∃ x, Witness D S F t o x) : ByColumns D S F t := by
  intro o
  obtain ⟨x,hx⟩ := h o
  have hc := hx.central
  rw [(ordered t o).genuine_parameter (ordered_good t o),ordered_lengths] at hc
  have hb : D.Bound t.group t.shape.colLens x := ⟨hc,hx.bound⟩
  have ht : (D.M.rep t.group x).Simple ∧
      Support (D.cycle t.group t.shape.colLens x) o.val.val := by
    rcases hx.geometric with h|h
    · exact h
    obtain ⟨hs,hr⟩ := (hp.top t).irreducible
      (hp.series _ _ hx.member) hb hx.realizes.source h
    exact ⟨hs,support_of_single hr⟩
  have hs : D.Simple t.group x := ⟨hx.member,ht.1⟩
  exact ⟨⟨x,hs,hp.primitive t x hs hb⟩,ht.2,hx.realizes⟩

def fromWitnesses (hv : Vogan F) (hp : D.PrimitiveInput)
    (hu : ∀ t, Upper D t) (h : ∀ t o, ∃ x, Witness D S F t o x) : Models D :=
  ⟨S,F,hv,classify_all hu (fun t ↦ byColumns t hp (h t))⟩

end BMSZ.Theory.GoodUnitary.Fair
