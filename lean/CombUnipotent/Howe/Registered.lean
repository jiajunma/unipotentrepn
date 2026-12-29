import CombUnipotent.Howe.RealCatalog
import CombUnipotent.Theory.GoodIntegralActualGoodScope

/-!
# Discharging the two registered Howe inputs

The first theorem treats a singleton scope. The second covers every
valid pair in the normalized catalog and isolates the other fields of
the initial scope.
-/

noncomputable section
namespace BMSZ
open Analysis Analysis.SectionTen.InductionStep Theory Theory.GoodIntegral
open Theory.GoodCoinvariant Theory.GoodParameter

namespace Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

theorem howe_assumptions {S A : ClassicalGroup} (P : SchrödingerPair S A) :
    LocalAssumptions P.howeData :=
  { Actual.vacant with
    howeBilinear := P.howeData_bilinear
    howeClosure := P.howeData_closed }

end Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

namespace Theory.GoodIntegral.Actual.GoodRows

variable {D : LocalData} {M : Models} (b : Catalog D M)

theorem real_basic_iff (a : OscillatorChoice.SmoothAtlas b) :
    LocalAssumptions (core (plain b)) ↔
      (∀ s z v, TypeAPacket.Duflo (b s z v).R) ∧
      (∀ s z, (category (M.atlas s z)).FiniteLength) := by
  rw [basic_iff]
  exact ⟨fun h ↦ ⟨h.1,h.2.1⟩,fun h ↦ ⟨h.1,h.2,OscillatorChoice.real_howe b a⟩⟩

end Theory.GoodIntegral.Actual.GoodRows
end BMSZ
