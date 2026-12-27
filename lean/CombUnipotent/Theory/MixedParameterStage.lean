import CombUnipotent.Theory.MixedParameterPoint

/-! # The actual mixed stage and the stable annihilator -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (k : Key) (flip : Bool)

/-- The first ideal is used in the oriented quaternionic chart.
Otherwise use the stable ideal on the full complex group. -/
def ideal : TwoSidedIdeal (model b k).R :=
  let χ := character b k flip
  let d := LocalAssumptions.duflo _ (model b k).registered
  if Exceptional k.xs k.s then TypeAPacket.maximal d χ else (model b k).F.core d χ

def stage : Stage where
  toClassicalGroup := (model b k).base
  rows := k.xs
  positive := k.orbit.positive
  sorted := k.orbit.sorted.pairwise
  dimension := by
    rw [← k.size]
    exact b.dimension k.witness
  cycle := 0
  cycles := assignment (model b k).cover
    (diagram (bvFull k.xs (root (model b k).base.sig.kind))
      (bvFull_sorted _ k.orbit.sorted _)).colLens
  R := (model b k).R
  Z := (model b k).Z
  dirs := (model b k).dirs
  add := (model b k).add
  neg := (model b k).neg
  center := (model b k).center
  ideal := ideal b k flip

theorem kind : (stage b k flip).sig.kind = k.s := (model b k).kind

theorem signs : (stage b k flip).signs = k.z := (model b k).signs

def frame : OrbitFrame (stage b k flip) := ⟨(model b k).cover.finite⟩

theorem cycles : (stage b k flip).cycles = assignment (model b k).cover
    (frame b k flip).orbit := rfl

theorem characters : CharacterLaw (stage b k flip) :=
  (frame b k flip).characters (model b k).cover (cycles b k flip)

theorem reads : (frame b k flip).Reads :=
  (frame b k flip).reading_of_assignment (model b k).cover (cycles b k flip)

variable {E : LocalData} (h : E.enveloping (stage b k flip).R)

def point : Central.Parameters E (stage b k flip) where
  registered := h
  F := (model b k).F
  input := (model b k).input
  χ := character b k flip
  eval := evaluation b k flip
  coordinate := coordinate b k flip

def adjoint : (point b k flip h).Action where
  adj := (model b k).adj
  fixed := (model b k).fixed
  pfaffian := (model b k).pfaffian

variable [LocalAssumptions E]

theorem ordinary (hn : ¬Exceptional k.xs k.s) :
    (stage b k flip).ideal = (point b k flip h).ideal := by
  change (ideal b k flip : Set (model b k).R) = _
  rw [ideal,ite_eq_right hn]
  rfl

theorem oriented (he : Exceptional k.xs k.s) :
    (stage b k flip).ideal = (point b k flip h).left := by
  change (ideal b k flip : Set (model b k).R) = _
  rw [ideal,ite_eq_left he]
  rfl

theorem maximal : Maximal ((action (model b k).F).Admissible (character b k flip))
    (point b k flip h).ideal :=
  ((action (model b k).F).maximal_iff (point b k flip h).duflo _ _).mpr rfl

end BMSZ.Theory.MixedParameter
