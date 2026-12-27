import CombUnipotent.Theory.GoodParameterForms

/-! # The canonical ideal and geometric cycle assignment at a parameter -/

noncomputable section

namespace BMSZ.Theory.GoodParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open GoodTower
open GoodCoinvariant Analysis.SectionTen.Moment.Cycle.Stabilizer
open FamilyBounds

namespace Catalog
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M) (k : Parameter)

/-- The group and Harish-Chandra coordinates are fixed once for a
signature. Only the evaluated ideal and its dual orbit use the input
partition. The chart carries no cycle prediction. -/
def stage : Stage where
  toClassicalGroup := (b.realForm k).base
  rows := k.xs
  positive := k.orbit.positive
  sorted := k.orbit.sorted.pairwise
  dimension := b.dimension k
  cycle := 0
  cycles := lines (b.realForm k).cover (bvCols k.xs (root k.s))
  R := (b.realForm k).R
  Z := (b.realForm k).Z
  dirs := (b.realForm k).dirs
  add := (b.realForm k).add
  neg := (b.realForm k).neg
  center := (b.realForm k).center
  ideal := TypeAPacket.maximal (LocalAssumptions.duflo _ (b.realForm k).registered) (b.character k)

theorem kind : (b.stage k).sig.kind = k.s := (b.realForm k).kind

theorem signs : (b.stage k).signs = k.z := (b.realForm k).signs

theorem input : OrbitInput (b.stage k).rows (root (b.stage k).sig.kind) := by
  rw [b.kind k]
  exact k.orbit

theorem unique {l : Parameter} (h : (b.stage k).rows = (b.stage l).rows)
    (e : (b.stage k).sig.kind = (b.stage l).sig.kind)
    (q : (b.stage k).signs = (b.stage l).signs) : k = l :=
  Parameter.ext h ((b.kind k).symm.trans (e.trans (b.kind l)))
    ((b.signs k).symm.trans (q.trans (b.signs l)))

theorem injective : Function.Injective b.stage := by
  intro k l h
  apply b.unique k <;> rw [h]

variable {E : LocalData} (h : E.enveloping (b.stage k).R)

def point : Central.Parameters E (b.stage k) where
  registered := h
  F := (b.realForm k).F
  input := (b.realForm k).input
  χ := b.character k
  eval := (b.realForm k).eval _ _
  coordinate := b.coordinate k

def adjoint : (b.point k h).Action where
  adj := (b.realForm k).adj
  fixed := (b.realForm k).fixed
  pfaffian := (b.realForm k).pfaffian

variable [LocalAssumptions E]

theorem chosen : (b.stage k).ideal = (b.point k h).left := rfl

theorem chart {T : Tower} {C : Charts T} (u : Position C (b.stage k) k.s k.z) :
    (b.point k h).Chart (action (b.realForm k).F) u :=
  GoodParameter.chart _ (b.input k) _ u (b.chosen k h)

theorem maximal : Maximal ((action (b.realForm k).F).Admissible (b.character k))
    (b.point k h).left :=
  GoodParameter.maximal (b.point k h) (b.input k) _

end Catalog

end BMSZ.Theory.GoodParameter
