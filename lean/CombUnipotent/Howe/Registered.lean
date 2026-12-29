import CombUnipotent.Howe.RealCatalog
import CombUnipotent.Theory.GoodIntegralActualGoodScope

/-! # Category and enveloping algebra inputs on the real catalog -/

noncomputable section
namespace BMSZ
open Analysis Analysis.SectionTen.InductionStep Theory Theory.GoodIntegral
open Theory.GoodCoinvariant Theory.GoodParameter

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
