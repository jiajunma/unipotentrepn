import CombUnipotent.Howe.ChartLength
import CombUnipotent.Howe.RealCatalog
import CombUnipotent.Theory.GoodIntegralOscillatorRows
import CombUnipotent.Theory.GoodIntegralFixedInduced
import CombUnipotent.Theory.GoodIntegralOpenOriginal
import CombUnipotent.Theory.SiegelEndpointCriteria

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

/-- The group and oscillator comparisons use no registry. Keep the remaining
tests from the input data, discarding the unrelated induction and lift lists. -/
def core (D : LocalData) : LocalData :=
  { D with
    globalizations := ∅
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
    fullLifts := fun _ ↦ ∅ }

/-- On a valid pair the two charts identify the actual smooth categories
and the normalized oscillator. The core contributes no Howe theorem. -/
theorem registered (hAtlas : OscillatorChoice.SmoothAtlas b) :
    (OscillatorChoice.models b).Registered where
  categories s z v := OscillatorChoice.real_chart b hAtlas s z v
  pairs s z w h := OscillatorChoice.real_model b hAtlas s z w h.1 h.2

/-- The same real form in a different list of local assumptions. -/
def forms : Catalog (core D) (OscillatorChoice.models b) :=
  fun s z h ↦ {OscillatorChoice.catalog b s z h with registered := (b s z h).registered}

end BMSZ.Theory.GoodIntegral.Actual
