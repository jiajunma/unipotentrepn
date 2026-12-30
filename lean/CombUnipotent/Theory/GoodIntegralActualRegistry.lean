import CombUnipotent.Theory.GoodIntegralActualIntegralPlan

/-! # One local domain for the classical inputs to the integral proof -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M) (hAtlas : OscillatorChoice.SmoothAtlas b)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))

/-- The actual histories determine the domain before any local theorem is used. -/
abbrev CycleDataAt := CharacterCycles b hAtlas t h (actualChoices b)

variable (c : CycleDataAt b hAtlas t h)

open GoodIntegral.OscillatorChoice.Rallis.CW

/-- The list on the actual flags. Membership of a full lift means exactly
that the row occurs at a step with the specified source series. -/
def combinedList : LocalData :=
  Images.Ordinary.onAmbients { SiegelCriterion.empty (scope b hAtlas t h (actualChoices b)) with
    principalGroups := (principalList b).principalGroups
    scalarSeries := (principalList b).scalarSeries
    topFamilies := (familyList b hAtlas t h (actualChoices b) c).topFamilies
    characterFamilies := (familyList b hAtlas t h (actualChoices b) c).characterFamilies }

theorem no_comparison : (combinedList b hAtlas t h c).siegel = ∅ := rfl

end BMSZ.Theory.GoodIntegral.Actual
