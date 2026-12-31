import CombUnipotent.Theory.TypeAPacketAtlas

/-! # Building the unitary packet from (2.2) instead of identifying two sets -/

noncomputable section

namespace BMSZ.Theory.TypeAPacket
open BMSZ.Orbit BMSZ.TypeA BMSZ.UnitaryFock
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open scoped ComplexConjugate

open UnitaryLift

/-- The underlying actions, classical group coordinates and geometric
invariants. The special unipotent predicate is not an input. -/
structure UnitaryFamily where
  M : UnitaryFock.System
  A : TypeA.Induction.Family
  coordinates : Covariant.Coordinates M
  frame : ∀ g, Frame (M.G g) (g.2.1 + g.2.2)
  bound : ∀ g, DualPart → Action (M.G g) → Prop
  cycle : GroupLabel → DualPart → M.R → SYD → ℕ
  test : ∀ g : GroupLabel, Module.End ℂ (A.V g.2) → Test (M.G g)

namespace UnitaryFamily
variable (C : UnitaryFamily) (g : GroupLabel) (xs : DualPart)

def deck : Deck (C.M.G g) := unitary (C.coordinates g)

abbrev Packet := (C.frame g).Packet (C.deck g) xs (C.M.rep g)

abbrev Point := (C.frame g).Point (C.deck g) xs (C.bound g xs) (C.M.rep g)

abbrev Geometry := (C.frame g).Geometry (C.deck g) xs (C.bound g xs)

def data : Data where
  M := C.M
  A := C.A
  cw g := {x | C.M.rep g x ∈ (C.frame g).cw ∧ (C.deck g).Genuine (C.M.rep g x)}
  central g μ x := ∃ q : (C.frame g).Regular (C.M.rep g x),
    Infinitesimal q.d (Subalgebra.center ℂ (C.frame g).R).val ((C.frame g).hc μ)
  bounded g ys x := C.bound g ys (C.M.rep g x)
  annihilated g ys x := (C.frame g).Killed ys (C.M.rep g x)
  cycle := C.cycle
  test := C.test

theorem irr (x : C.M.R) :
    C.data.Simple g x ↔ (C.frame g).Irr (C.deck g) (C.M.rep g x) := and_assoc

theorem member (x : C.M.R) :
    (C.data.Simple g x ∧ C.data.annihilated g xs x) ↔
      (C.frame g).Special (C.deck g) xs (C.M.rep g x) :=
  and_congr (C.irr g x) Iff.rfl

def classes : C.Packet g xs ≃ C.data.Packet g xs :=
  Equiv.subtypeEquivRight fun x ↦ (C.member g xs x).symm

theorem action (x : C.Packet g xs) :
    C.data.M.rep g (C.classes g xs x).val = C.M.rep g x.val := rfl

theorem genuine (x : C.data.Packet g xs) :
    Opposition.Genuine (C.coordinates g) (C.M.rep g x.val) := x.property.1.1.2

theorem point_iff (x : C.M.R) :
    (C.data.Simple g x ∧ C.data.Bound g xs x) ↔
      (C.frame g).AtPoint (C.deck g) xs (C.bound g xs) (C.M.rep g x) :=
  and_congr (C.irr g x) Iff.rfl

theorem primitive (h : C.Geometry g xs) (x : C.M.R) (hs : C.data.Simple g x) :
    C.data.Bound g xs x ↔ C.data.annihilated g xs x := by
  have e := (C.point_iff g xs x).trans ((h.identifies _).trans (C.member g xs x).symm)
  exact ⟨fun hb ↦ (e.mp ⟨hs,hb⟩).2,fun hi ↦ (e.mpr ⟨hs,hi⟩).2⟩

def read {p : ℕ} {hs : xs.SortedGE} {M : A.Model hs p}
    (w : M.Witness) (r : WallReading M (C.Point g xs)) (h : C.Geometry g xs) :
    M.U ≃ C.data.Packet g xs :=
  (WallReading.packet w r h).trans (C.classes g xs)

theorem read_lift {p : ℕ} {hs : xs.SortedGE} {M : A.Model hs p}
    (w : M.Witness) (r : WallReading M (C.Point g xs)) (h : C.Geometry g xs) (u : M.U) :
    (C.read g xs w r h u).val = (r.classes w u).val := rfl

end UnitaryFamily

end BMSZ.Theory.TypeAPacket
