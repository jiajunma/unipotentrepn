import CombUnipotent.Theory.GoodIntegralActualOrdinary
import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalRallis

/-! # Exact reduction of the lower tests to simplicity on the actual quotients -/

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

open OscillatorChoice.Rallis
open ClassicalGroup.Family ClassicalGroup.Family.SiegelFactors
variable [LocalAssumptions (core b)]

/-- The constraint involves only irreducibility, independently of any Haar form. -/
def LowerSimple (u : Tests b) : Prop :=
  ∀ i, let P := (standard b u i).problem
    ∀ hc : P.s = .Cstar, SiegelResidual.Simple (LowerFamily.Z P hc)

theorem lower_simple_iff (u : Tests b) :
    (∀ P ∈ lowerTests b (standard b u), P.Model) ↔ LowerSimple b u := by
  constructor
  · intro e i
    dsimp only
    intro hc
    apply (LowerFamily.tests_iff _ hc).mp
    exact fun a r ↦ e _ ⟨i,hc,a,r,rfl⟩
  rintro h _ ⟨i,hc,a,r,rfl⟩
  exact (LowerFamily.tests_iff _ hc).mpr (h i hc) a r

theorem simple_tests_iff :
    LocalAssumptions (testList b) ↔ ∃ u : Tests b, LowerSimple b u := by
  constructor
  · intro a
    let _ := a
    exact ⟨upper_models b,fun i hc ↦ (LowerFamily.tests_iff _ hc).mp
      (lower_models b _ i hc)⟩
  rintro ⟨u,s⟩
  refine {vacant with oscillatorModel := ?_}
  intro P h
  rw [required b u] at h
  exact h.elim ((tests_iff b).mp u P) ((lower_simple_iff b u).mpr s P)

theorem lower_unitary (u : Tests b) (s : LowerSimple b u) (i : Index (forms b).stages)
    (hc : (standard b u i).problem.s = .Cstar) :
    let P := (standard b u i).problem
    let Z := LowerFamily.Z P hc
    ∀ r : Lower P.xs, UnitaryForm (fun g ↦ SiegelResidual.row Z r g)
      (Average.haar (Z.d r) (SiegelVacuum.lower Z P.setup P.factors.k hc r)) :=
  fun r ↦ Orbital.lower_strict _ hc _ r (s i hc r)

end BMSZ.Theory.GoodIntegral.Actual
