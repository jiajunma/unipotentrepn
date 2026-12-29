import CombUnipotent.Analysis.IntegralCycleReflectionLaw
import CombUnipotent.Analysis.NativeAxes
import CombUnipotent.Analysis.IntegralCycleFamilyCover

/-!
# The compact lifts before choosing an induction stage

Use the common family cover directly, before assigning any orbit
or central character. On an induction stage the real lift agrees
definitionally with the prescribed cycle lift.
-/

noncomputable section
namespace BMSZ.AC.ClassicalLift
open Module Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.Moment Analysis.Symplectic Analysis.Heisenberg
open ClassicalSpace ClassicalSpace.PolarOrbit
open Cycle.Stabilizer.SquareRoot
open scoped Classical

open Cycle.Stabilizer

abbrev Points (S : ClassicalGroup) := FamilyBounds.GroupOf S

abbrev source (S A : ClassicalGroup) := FamilyBounds.src S A

abbrev target (S A : ClassicalGroup) := FamilyBounds.tgt S A

abbrev compactLift {S : ClassicalGroup} (a : Two.CompactLine S.native.defining) :=
  FamilyBounds.compact a

theorem stage_lift {T : Stage} (t : Two.CompactLine T.native.defining) :
    compactLift t = lift t := rfl

end BMSZ.AC.ClassicalLift
