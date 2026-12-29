import CombUnipotent.Howe.Combined
import CombUnipotent.Howe.ChartCategory
import CombUnipotent.Theory.GoodIntegralActualGood

/-!
# The good parameter theorem with the Howe fields discharged

On a real catalog with the native smooth categories the existing
combined scope suffices after deleting the pair and joint assumptions.
Both the preliminary scope and the conclusion use the same group charts.
-/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Actual.GoodRows
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open GoodTower GoodCoinvariant GoodParameter GoodOscillator
open OscillatorChoice (SmoothAtlas real_weak real_length)
open scoped Classical

variable {D : LocalData} {M : Models} (b : Catalog D M)

theorem real_core_iff (a : SmoothAtlas b) :
    LocalAssumptions (core (plain b)) ↔
      (∀ s z v, TypeAPacket.Duflo (b s z v).R) ∧
      (∀ s z, ¬ Parameter.Valid s z → (category (M.atlas s z)).FiniteLength) := by
  rw [real_basic_iff b a]
  constructor
  · exact fun h ↦ ⟨h.1,fun s z _ ↦ h.2 s z⟩
  rintro ⟨f,g⟩
  refine ⟨f,fun s z ↦ ?_⟩
  by_cases e : Parameter.Valid s z
  · exact real_length b a s z e
  exact g s z e

/-- A catalog can have no objects outside the parameter range. -/
theorem real_core_empty (a : SmoothAtlas b)
    (e : ∀ s z, ¬ Parameter.Valid s z → (M.atlas s z).cw = ∅) :
    LocalAssumptions (core (plain b)) ↔ (∀ s z v, TypeAPacket.Duflo (b s z v).R) := by
  rw [real_core_iff b a]
  refine and_iff_left ?_
  intro s z hn X hX
  change X ∈ (M.atlas s z).cw at hX
  rw [e s z hn] at hX
  exact False.elim hX

variable (k : Parameter) (w : WallAt b k) (t : LieModels b) (a : SmoothAtlas b)
  (c : Cycles b k w t (real_weak b a))

theorem real_inputs_iff :
    LocalAssumptions (inputs b k w t (real_weak b a) c) ↔
      LocalAssumptions (remaining M (inputs b k w t (real_weak b a) c)) ∧
      Transfers (inputs b k w t (real_weak b a) c) :=
  combined_iff_real (onWall b k w) (differential b k w t) (weak b k w (real_weak b a)) c a

/-- The unmodified conclusion at the parameter. The remaining inputs
include Przebinda's identity on the same rows as the joint quotients. -/
theorem theorem_2_1_good_real
    [z : LocalAssumptions (remaining M (inputs b k w t (real_weak b a) c))]
    (u : Transfers (inputs b k w t (real_weak b a) c)) :
    ConclusionAt (onWall b k w) (differential b k w t)
      (weak b k w (real_weak b a)) c k (z := (real_inputs_iff b k w t a c).mpr ⟨z,u⟩) :=
  theorem_2_1_good b k w t (real_weak b a) c (z := (real_inputs_iff b k w t a c).mpr ⟨z,u⟩)

end BMSZ.Theory.GoodIntegral.Actual.GoodRows
