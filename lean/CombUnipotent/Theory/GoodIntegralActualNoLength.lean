import CombUnipotent.Theory.GoodIntegralActualTransitions
import CombUnipotent.Theory.SiegelBoundsAll

/-! # Removal of the last scalar length hypotheses from all actual lists -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
attribute [local instance] SiegelRegistered.assumptions

variable {D : LocalData} {M : Models} (b : Catalog D M)


theorem restore_lengths {E : LocalData} (a : LocalAssumptions (omitLengths E)) :
    LocalAssumptions E :=
  {a with principalLength := fun P _ ↦ SiegelLength.bounds_all P}

theorem omit_lengths_iff (E : LocalData) :
    LocalAssumptions (omitLengths E) ↔ LocalAssumptions E :=
  ⟨restore_lengths,without_lengths⟩

variable [LocalAssumptions (core b)] [LocalAssumptions (testList b)]

theorem principal_closed_iff :
    LocalAssumptions (principalList b) ↔
      ∀ i, OscillatorChoice.Rallis.CW.ClosedAt (actualChoices b i).problem.R := by
  rw [principal_iff]
  exact ⟨fun a i ↦ (a i).1,fun c i ↦ ⟨c i,fun _ ↦ SiegelLength.bounds_all _⟩⟩

theorem principal_comparison
    (c : ∀ i, OscillatorChoice.Rallis.CW.ClosedAt (actualChoices b i).problem.R)
    (i : Index (forms b).stages) : (actualChoices b i).problem.Rallis :=
  SiegelLength.comparison_all _ (c i) (lower_models b _ i)

end BMSZ.Theory.GoodIntegral.Actual
