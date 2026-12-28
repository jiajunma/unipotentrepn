import CombUnipotent.Theory.GoodIntegralInducedDimension

/-! # The doubled stage and the genuine envelope action on sections -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.OpenCell.Compact ClassicalGroup
open GoodOscillator WavefrontRow
open scoped Classical

namespace Induced
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS

variable {A : Stage} {U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A.toClassicalGroup U R s xs q i)
  (u : Z.family.Coordinates k)

/-- Harish-Chandra coordinates on the enveloping algebra of the same
cover. They are independent of a representation and of a character. -/
structure Coordinates {U : ClassicalGroup} (a : U.CoverData) where
  Z : Type
  center : Center U.sig Z (Envelope (realLie a))

variable (C : Coordinates (Z.phase i).target) (Y : Sections U)
  (w : WeakAction (S := U) Y.τ)

def stage : Stage := by
  have := Moment.separating (X := Y.X)
  let a := (Z.phase i).target
  exact {
    toClassicalGroup := U
    rows := targetRows Z u
    positive := rows_pos _ _ A.positive
    sorted := rows_sorted _ _ _
    dimension := dimension Z u
    cycle := 0
    cycles := Z.family.D
    R := Envelope (realLie a)
    Z := C.Z
    dirs := GoodOscillator.directions a
    add := GoodDirections.Generators.add a (generators a)
    neg := GoodDirections.Generators.neg a (generators a)
    center := C.center
    ideal := algebraicAnn U.native.K.subtype Y.τ ((standard a).action w) }

def model : ModelAt (stage Z u C Y w) := standard (Z.phase i).target

theorem native : (stage Z u C Y w).toClassicalGroup = U := rfl

end Induced
end BMSZ.Theory.GoodIntegral
