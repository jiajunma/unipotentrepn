import CombUnipotent.Theory.GoodIntegralPlaneMultiplication
import CombUnipotent.Theory.GoodIntegralSectionMultiplication

/-! # The native Siegel flag supplies the multiplication chart -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity

attribute [local instance] ClassicalGroup.dk_compact

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}

theorem native_multiplication (u : F.Coordinates k) :
    Nonempty (Multiplication u.frame.native.large R.native.K.subtype) := by
  let p := u.frame.native
  exact diagonal_multiplication p.forms p.space (p.splitCoordinates.isometry p.space p.form)
    (p.splitCoordinates.middle p.space p.form) p.form p.size p.diagonal p.splitCoordinates.image
    p.proper (u.C₃.finite (F.phase k).large) continuous_subtypeVal Subtype.val_injective

end Directional

end BMSZ.Theory.GoodIntegral
