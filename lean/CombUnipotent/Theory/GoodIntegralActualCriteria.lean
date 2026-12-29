import CombUnipotent.Theory.GoodIntegralActualTheorem
import CombUnipotent.Theory.SiegelCriterionModels

/-! # From the compact and distributional models to all flag comparisons -/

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

open SiegelEndpoint (endpoint)
variable [LocalAssumptions (core D)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)

/-- At the endpoint only the two compact-finite modules and the
globalization inputs are used. Away from it use the distribution,
closed image and compact type criteria for the constructed series. -/
def Criteria {L : Stages} (G : Choices L) : Prop :=
  ∀ i, if endpoint (G i).problem then Nonempty (SiegelFourier.HC (G i).problem)
       else SiegelCriterion.Models (G i).problem

theorem Criteria.compact (a : Criteria F) (i : Index (forms b).stages)
    (he : endpoint (F i).problem) : Nonempty (SiegelFourier.HC (F i).problem) := by
  simpa only [he,↓reduceIte] using a i

theorem Criteria.comparisons
    (g : ∀ i, InducedInputs (base b hAtlas t h F i) (F i).u) :
    Comparisons b hAtlas t h F :=
  ⟨g⟩

end BMSZ.Theory.GoodIntegral.Actual
