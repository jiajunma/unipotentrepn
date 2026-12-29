import CombUnipotent.Howe.ScalarProblems
import CombUnipotent.Howe.CombinedApplication

/-! # Removing all selected oscillator tests from the combined hypotheses -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open GoodTower GoodCoinvariant GoodParameter GoodOscillator
open OscillatorChoice (SmoothAtlas real_weak)

/-- The selected auxiliary problems have been solved on their actual domain. -/
def residual (M : Models) (L : LocalData) : LocalData :=
  { remaining M L with oscillatorTests := ∅ }

theorem restrict_residual (M : Models) {L : LocalData} (z : LocalAssumptions L) :
    LocalAssumptions (residual M L) where
  __ := restrict_remaining M z
  oscillatorModel := vacant.oscillatorModel

variable {D : LocalData} {M : Models} (b : Catalog D M)
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v)) (c : CycleDataAt b t h)

theorem actual_iff (a : SmoothAtlas b) :
    LocalAssumptions (combinedList b t h c) ↔
      LocalAssumptions (residual M (combinedList b t h c)) ∧
      Transfers (combinedList b t h c) := by
  refine ⟨fun z ↦ ⟨restrict_residual M z,z.przebinda⟩,?_⟩
  rintro ⟨z,u⟩
  exact combined_restore b t h c a {z with oscillatorModel := combined_models b t h c} u

namespace GoodRows
open scoped Classical

variable (k : Parameter) (w : WallAt b k) (a : SmoothAtlas b)
  (v : Cycles b k w t (real_weak b a))

theorem actual_inputs_iff :
    LocalAssumptions (inputs b k w t (real_weak b a) v) ↔
      LocalAssumptions (residual M (inputs b k w t (real_weak b a) v)) ∧
      Transfers (inputs b k w t (real_weak b a) v) :=
  actual_iff (onWall b k w) (differential b k w t) (weak b k w (real_weak b a)) v a

theorem theorem_2_1_good_actual
    [z : LocalAssumptions (residual M (inputs b k w t (real_weak b a) v))]
    (u : Transfers (inputs b k w t (real_weak b a) v)) :
    ConclusionAt (onWall b k w) (differential b k w t)
      (weak b k w (real_weak b a)) v k (z := (actual_inputs_iff b t k w a v).mpr ⟨z,u⟩) :=
  theorem_2_1_good b k w t (real_weak b a) v (z := (actual_inputs_iff b t k w a v).mpr ⟨z,u⟩)

end GoodRows
end BMSZ.Theory.GoodIntegral.Actual
