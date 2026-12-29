import CombUnipotent.Theory.GoodIntegralActualMeasured
import CombUnipotent.Theory.GoodIntegralActualByFamily

/-! # Absolute convergence, the two quotient orders and Theorem 2.1 -/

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

variable [LocalAssumptions (core D)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  [LocalAssumptions (scope b hAtlas t h (actualChoices b))]

variable (c : CharacterCycles b hAtlas t h (actualChoices b))
  [LocalAssumptions (familyList b hAtlas t h (actualChoices b) c)]

/-- On the specified real forms, the analytic estimates cover the exact charts
and the entire integral plan used for the Pieri classification. -/
theorem theorem_2_1_integrals :
    let F := actualChoices b
    let e := Assembly.of_all_characters b hAtlas t h F (on_families b hAtlas t h c)
    UpperHaar b ∧ (∀ i, LowerHaar (F i).problem) ∧ (∀ i, (F i).problem.Rallis) ∧
    e.Measured b hAtlas t h F ∧ e.Conclusion b hAtlas t h F := by
  obtain ⟨u,l,r,g⟩ := by_families b hAtlas t h c
  exact ⟨u,l,r,Assembly.measured b hAtlas t h _ _,g⟩

end BMSZ.Theory.GoodIntegral.Actual
