import CombUnipotent.Theory.TypeAPacketTable
import CombUnipotent.Theory.GoodUnitaryFairEnumeration

/-! # Good parity from the geometry of individual column modules -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift GoodUnitary.Fair

namespace UnitaryFamily
variable {C : UnitaryFamily} {F : Derived} {t : PUP}

/-- Actual smooth modules, one per signed diagram. The central input
is written at the derived functor parameter before the calculation
identifying it with the target half-neutral element. -/
structure Columns (C : UnitaryFamily) (F : Derived) (t : PUP) where
  P : A.Unitary t.shape.colLens_sorted t.group.1 t.group.2
  point : C.Place P
  counting : point.Counting
  atlas : (C.frame t.group).Atlas (C.M.rep t.group)
  regular : (C.frame t.group).Differentiated
  space : Labels t → Action (C.M.G t.group)
  member : ∀ o, space o ∈ (C.frame t.group).cw
  simple : ∀ o, (space o).Simple
  occurrence : ∀ o, Occurs (space o) (Column (D := C.data) C.coordinates F t o)
  central : ∀ o, ∃ q : (C.frame t.group).Regular (space o),
    Infinitesimal q.d (Subalgebra.center ℂ (C.frame t.group).R).val
      ((C.frame t.group).hc (translate t.group.1.toNat
        ((ordered t o).infinitesimal ((ordered t o).weight t.group.1))))
  bound : ∀ o, C.bound t.group t.shape.colLens (space o)
  invariant : ∀ {X Y : Action (C.M.G t.group)}, Action.Match X Y → point.top X = point.top Y
  support : ∀ o, point.top (space o) = {o.val.val}

namespace Columns
variable (B : Columns C F t) (o : Labels t)

theorem genuine : (C.deck t.group).Genuine (B.space o) :=
  (B.occurrence o).genuine (B.simple o)

theorem character : ∃ q : (C.frame t.group).Regular (B.space o),
    q.Central t.shape.colLens := by
  obtain ⟨q,hq⟩ := B.central o
  rw [(ordered t o).genuine_parameter (ordered_good t o),ordered_lengths] at hq
  exact ⟨q,hq⟩

theorem special :
    (C.frame t.group).Special (C.deck t.group) t.shape.colLens (B.space o) :=
  (B.point.geometry.identifies _).mp
    ⟨⟨B.member o,B.genuine o,B.simple o⟩,B.character o,B.bound o⟩

theorem exists_match : ∃ x : C.data.Packet t.group t.shape.colLens,
    Nonempty (Action.Match (C.M.rep t.group x.val) (B.space o)) := by
  obtain ⟨x,⟨m⟩⟩ := B.atlas.realizes B.regular (B.special o)
  exact ⟨C.classes _ _ x,⟨inverse m⟩⟩

def label : C.data.Packet t.group t.shape.colLens := (B.exists_match o).choose

def comparison : Action.Match (C.M.rep t.group (B.label o).val) (B.space o) :=
  (B.exists_match o).choose_spec.some

theorem top : B.point.top (C.M.rep t.group (B.label o).val) = {o.val.val} :=
  (B.invariant (B.comparison o)).trans (B.support o)

theorem injective : Function.Injective B.label := by
  intro i j he
  have hi := B.top i
  rw [he,B.top j] at hi
  exact Subtype.ext (Subtype.ext (Set.singleton_injective hi.symm))

end Columns
end UnitaryFamily

end BMSZ.Theory.TypeAPacket
