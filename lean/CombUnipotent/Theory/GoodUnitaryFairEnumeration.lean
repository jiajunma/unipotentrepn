import CombUnipotent.Theory.GoodUnitaryFairModels

/-! # A one-sided count and realization by column parabolics -/

noncomputable section

namespace BMSZ.Theory.GoodUnitary.Fair
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open scoped ComplexConjugate

open Covariant UnitaryLift

variable {D : Data} {S : Coordinates D.M} {F : Derived} (t : PUP)

/-- Work over a signed diagram directly, with no lift choices. -/
abbrev Labels (t : PUP) := SignFixed t.shape t.group.2

def ordered (o : Labels t) : Blocks t.group.2 :=
  Blocks.ofSigned (E := o.val.val) o.property
    (by rw [o.val.property]; exact lengths_positive _)

theorem ordered_lengths (o : Labels t) : (ordered t o).lengths = t.shape.colLens :=
  (column_sizes o.val.val).trans o.val.property

theorem ordered_good (o : Labels t) : TypeA.Good t.group.1 (ordered t o).lengths := by
  rw [ordered_lengths]
  exact t.good

theorem signed_count : Nat.card (Labels t) = unitaryCount t.group.1 t.shape.colLens t.group.2 := by
  have hc := (thm_12_5_indices t.shape.colLens_sorted (lengths_positive _) t.good t.group.2).2
  rw [show diagram t.shape.colLens t.shape.colLens_sorted = t.shape from
    YoungDiagram.ofColLens_colLens _] at hc
  exact (eq_7_11 _ _).symm.trans hc

def Upper (D : Data) (t : PUP) : Prop :=
  Finite (D.Packet t.group t.shape.colLens) ∧
    Nat.card (D.Packet t.group t.shape.colLens) ≤ unitaryCount t.group.1 t.shape.colLens t.group.2

/-- The positive support of the top cycle. No multiplicity is prescribed. -/
def Support (c : SYD → ℕ) (E : SYD) : Prop := ∀ T, 0 < c T ↔ T = E

theorem support_unique {c : SYD → ℕ} {E E' : SYD} (h : Support c E) (h' : Support c E') :
    E = E' := (h' E).mp ((h E).mpr rfl)

def Column (S : Coordinates D.M) (F : Derived) (t : PUP) (o : Labels t) : Action (D.M.G t.group) :=
  retwist (S t.group) (F _ (ordered t o) ((ordered t o).weight t.group.1))

/-- One witness per signed diagram, with no surjectivity hypothesis. -/
def ByColumns (D : Data) (S : Coordinates D.M) (F : Derived) (t : PUP) : Prop :=
  ∀ o : Labels t, ∃ x : D.Packet t.group t.shape.colLens,
    Support (D.cycle t.group t.shape.colLens x.val) o.val.val ∧
    Occurs (D.M.rep t.group x.val) (Column (D := D) S F t o)

theorem classify (hu : Upper D t) (hw : ByColumns D S F t) :
    ∃ e : Labels t ≃ D.Packet t.group t.shape.colLens,
      ∀ o, Support (D.cycle t.group t.shape.colLens (e o).val) o.val.val ∧
        Occurs (D.M.rep t.group (e o).val) (Column (D := D) S F t o) := by
  choose f hf using hw
  have hi : Function.Injective f := by
    intro o o' he
    have h := (hf o).1
    rw [he] at h
    exact Subtype.ext (Subtype.ext (support_unique h (hf o').1))
  obtain ⟨hf',hc⟩ := hu
  rw [← signed_count] at hc
  have hb := (Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi,le_antisymm (Nat.card_le_card_of_injective f hi) hc⟩
  exact ⟨Equiv.ofBijective f hb,hf⟩

theorem classify_all (hu : ∀ t, Upper D t) (hw : ∀ t, ByColumns D S F t) :
    Classification D S F := by
  intro t x
  obtain ⟨e,he⟩ := classify t (hu t) (hw t)
  obtain ⟨o,rfl⟩ := e.surjective x
  exact ⟨ordered t o,ordered_lengths t o,_,(ordered t o).canonical (ordered_good t o),(he o).2⟩

end BMSZ.Theory.GoodUnitary.Fair
