import CombUnipotent.Theory.GoodIntegralActualCompact

/-! # Strict positivity at the lower members and assembly of the comparison criteria -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate
open OscillatorChoice.Rallis ClassicalGroup.Family ClassicalGroup.Family.SiegelFactors
open SiegelFrobenius
open SiegelRegistered (endpoint)

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable [LocalAssumptions (core b)] [LocalAssumptions (testList b)]

/-- Use the upper instances and construct all smaller tests from the same list. -/
abbrev actualChoices := standard b (upper_models b)

theorem criteria_of_conditions (d : ∀ i, CompactConditions (actualChoices b i).problem) :
    Criteria (actualChoices b) := by
  intro i
  let Q := (actualChoices b i).problem
  change if endpoint Q then Nonempty (SiegelFourier.HC Q) else SiegelCriterion.Models Q
  have a : CompactConditions Q := d i
  unfold CompactConditions at a
  by_cases hc : Q.s = .Cstar
  · rw [dite_eq_left hc] at a
    by_cases hk : Q.xs.sum = 2
    · rw [ite_eq_left ⟨hc,hk⟩]
      simpa only [hk,↓reduceIte] using a
    rw [ite_eq_right (fun h ↦ hk h.2)]
    rw [ite_eq_right hk] at a
    obtain ⟨y⟩ := a
    exact y.models (lower_models b _ i hc)
  rw [ite_eq_right (fun h ↦ hc h.1)]
  rw [dite_eq_right hc] at a
  exact a.models hc

def LowerHaar (Q : SiegelProblem) : Prop :=
  ∀ (hc : Q.s = .Cstar) (r : Lower Q.xs),
    let Z := LowerFamily.Z Q hc
    let a := SiegelVacuum.lower Z Q.setup Q.factors.k hc r
    UnitaryForm (fun g ↦ SiegelResidual.row Z r g) (Average.haar (Z.d r) a) ∧
    ∀ x, 0 < (SiegelVacuum.average (Z.d r) a x (bar x)).re ↔
      x ∉ relations (Symplectic.source (Z.d r).ambient)

theorem lower_haar (i : Index (forms b).stages) :
    LowerHaar (actualChoices b i).problem := by
  intro hc r
  have a := LowerFamily.metric_of_tests (actualChoices b i).problem hc
    (lower_models b _ i hc) r
  exact ⟨a,Average.strict_of_unitary _ _ a⟩

end BMSZ.Theory.GoodIntegral.Actual
