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

/-- Character cycles are specified on the chosen family of sections. -/
abbrev CycleDataAt := CharacterCycles b hAtlas t h (actualChoices b)

variable (c : CycleDataAt b hAtlas t h)

open GoodIntegral.OscillatorChoice.Rallis.CW

/-- Add the two section families to the actual scope. The optional
transition indices impose no character conditions on doubled groups. -/
abbrev onFlags : LocalData :=
  { scope b hAtlas t h (actualChoices b) with
    scalarSeries := (principalIndex b).scalarSeries
    topFamilies := (familyList b hAtlas t h (actualChoices b) c).topFamilies
    characterFamilies := (familyList b hAtlas t h (actualChoices b) c).characterFamilies }

/-- The lists are determined before any transfer theorem is used. -/
abbrev combinedList := onFlags b hAtlas t h c

theorem combined_characters : (combinedList b hAtlas t h c).characters = D.characters := rfl

end BMSZ.Theory.GoodIntegral.Actual
