import CombUnipotent.Theory.GoodIntegralActualTheorem
import CombUnipotent.Theory.SiegelCriterionLedger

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

open SiegelRegistered (trim endpoint)
open SiegelCriterion (empty)
variable [LocalAssumptions (core b)]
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

theorem Criteria.comparisons (a : Criteria F)
    (g : ∀ i, InducedInputs (base b hAtlas t h F i) (F i).u) :
    Comparisons b hAtlas t h F :=
  ⟨a.compact b F,g⟩

theorem Criteria.assumptions [a₀ : LocalAssumptions (empty (scope b hAtlas t h F))]
    (a : Criteria F) : LocalAssumptions (trim (scope b hAtlas t h F)) := by
  let _ : LocalAssumptions (empty (trim (scope b hAtlas t h F))) := a₀
  apply SiegelCriterion.restore
  intro P hp
  obtain ⟨⟨i,rfl⟩,he⟩ := (siegel_iff b hAtlas t h F P).mp hp
  simpa only [he,↓reduceIte] using a i

end BMSZ.Theory.GoodIntegral.Actual
