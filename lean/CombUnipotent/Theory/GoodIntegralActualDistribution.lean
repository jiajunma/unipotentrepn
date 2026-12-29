import CombUnipotent.Theory.GoodIntegralActualResult

/-! # The full conclusion without any external Siegel decomposition -/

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

theorem Criteria.rallis (a : Criteria F) (i : Index (forms b).stages) : (F i).problem.Rallis := by
  have hi := a i
  split at hi
  · exact SiegelEndpoint.verified.rallis ⟨‹_›,.inl hi⟩
  exact hi.rallis

variable [LocalAssumptions (scope b hAtlas t h F)]

theorem Criteria.main
    (g : ∀ i, InducedInputs (base b hAtlas t h F i) (F i).u) :
    Result b hAtlas t h F (Criteria.comparisons b hAtlas t h F g) := by
  exact result b hAtlas t h F _

end BMSZ.Theory.GoodIntegral.Actual
