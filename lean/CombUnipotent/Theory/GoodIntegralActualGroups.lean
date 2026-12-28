import CombUnipotent.Theory.GoodIntegralOscillatorRows
import CombUnipotent.Theory.GoodIntegralFixedInduced
import CombUnipotent.Theory.SiegelRegisteredSameIdeal

/-! # Howe theory only for the oscillator actions of the catalog -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M)

/-- Only the two smooth categories and the oscillator made from their
real forms enter a Howe problem. The lift and Siegel lists start empty. -/
def core : LocalData :=
  { D with
    smoothCategories := {C | ∃ s z, C = category (M.atlas s z)}
    howePairs := {P | ∃ s z w, (OscillatorChoice.models b).pair s z w ∧
      P = (OscillatorChoice.models b).dualPair s z w}
    globalizations := ∅
    oscillatorTests := ∅
    principalGroups := ∅
    characterFamilies := ∅
    topFamilies := ∅
    germs := ∅
    expansionModels := ∅
    matchedModels := ∅
    regularModels := ∅
    nuclearModels := ∅
    kernelProblems := ∅
    scalarSeries := ∅
    orbitFrames := fun _ ↦ ∅
    fullLifts := fun _ ↦ ∅
    siegel := ∅ }

theorem registered : (OscillatorChoice.models b).Registered (core b) where
  categories s z := ⟨s,z,rfl⟩
  pairs s z w h := ⟨s,z,w,h,rfl⟩

theorem howe_iff (P : Pair) :
    P ∈ (core b).howePairs ↔
      ∃ s z w, Parameter.Valid s z ∧ Parameter.Valid s.dual w ∧
        P = (OscillatorChoice.models b).dualPair s z w := by
  change (∃ s z w, (Parameter.Valid s z ∧ Parameter.Valid s.dual w) ∧ _) ↔ _
  simp only [and_assoc]

/-- The same real form in a different list of local assumptions. -/
def forms : Catalog (core b) (OscillatorChoice.models b) :=
  fun s z h ↦ {OscillatorChoice.catalog b s z h with registered := (b s z h).registered}

end BMSZ.Theory.GoodIntegral.Actual
