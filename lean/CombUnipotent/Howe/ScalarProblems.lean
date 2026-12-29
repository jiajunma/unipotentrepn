import CombUnipotent.Howe.ScalarGraph
import CombUnipotent.Theory.GoodIntegralActualRegistry

/-!
# Discharging the auxiliary pair list in the integral argument

The finite Howe test is proved for every appearing scalar problem.
The stronger oscillator criterion is used only on the actual upper
and lower families selected by the existing integral construction.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral

namespace OscillatorChoice.Rallis

theorem Problem.scalar_fields (P : Problem) : P.howePair.Howe ∧ P.howePair.Closed :=
  ⟨OrdinaryPair.restricted_howe P.normalizedModel P.appears,
    OrdinaryPair.restricted_closed P.normalizedModel P.appears⟩

theorem Problem.scalar_ordinary (P : Problem) : P.Ordinary :=
  P.of_bilinear P.scalar_fields.2 P.scalar_fields.1

end OscillatorChoice.Rallis

namespace Actual
open GoodParameter GoodCoinvariant GoodOscillator
open OscillatorChoice.Rallis

variable {D : LocalData} {M : Models} (b : Catalog D M)

theorem scalar_inputs [LocalAssumptions (core b)] : LocalAssumptions (scalarPairs b) where
  __ := vacant
  howeBilinear := by
    rintro _ ⟨P,_,rfl⟩
    exact P.scalar_fields.1
  howeClosure := by
    rintro _ ⟨P,_,rfl⟩
    exact P.scalar_fields.2

theorem real_tests [LocalAssumptions (core b)] : LocalAssumptions (testList b) :=
  testList_of_ordinary b (fun P _ ↦ P.scalar_ordinary)

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b t h)

theorem combined_models (P : Problem) (hp : P ∈ (combinedList b t h c).oscillatorTests) :
    P.Model := by
  obtain ⟨a,hp⟩ := hp
  let _ := a
  exact (real_tests b).oscillatorModel P hp

end Actual
end BMSZ.Theory.GoodIntegral
