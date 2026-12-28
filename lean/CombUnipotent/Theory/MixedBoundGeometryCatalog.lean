import CombUnipotent.Theory.MixedBoundGeometryGood

/-! # Good parity on the fixed catalog with multiplicity-free lines -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module

variable {S : Stage} (u : OrbitFrame S)


open GoodCoinvariant
variable {D : LocalData} [LocalAssumptions D] {M : Models}
  (b : Catalog D M)

variable (k : Parameter)

abbrev goodFrame : OrbitFrame (b.stage k) := ⟨(b.realForm k).cover.finite⟩

def GoodEstimates : Prop :=
  Estimates (goodFrame b k) (b.point k (b.realForm k).registered)

/-- The maximal ideal on the compact-finite vectors in the concrete
good-parity catalog. -/
theorem catalog (h : GoodEstimates b k) : OrbitFrame.BoundedBK (b.stage k) := by
  let t := (b.realForm k).registered
  apply bounded_good (goodFrame b k) (b.point k t) (b.adjoint k t)
    (b.realForm k).cover _ (b.input k) h (b.chosen k t)
  rw [(goodFrame b k).orbit_good (b.input k),b.kind k]
  rfl

end BMSZ.Theory.MixedBound
