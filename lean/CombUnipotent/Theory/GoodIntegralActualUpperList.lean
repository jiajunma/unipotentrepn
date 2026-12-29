import CombUnipotent.Theory.GoodIntegralActualLowerSimple

/-! # Simplicity of the smaller quotients on the actual flags -/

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

/-- The lower family belongs to the same chosen upper diagram. -/
def SmallerSimple : Prop :=
  ∀ [LocalAssumptions (core b)], ∀ u : Tests b, LowerSimple b u

theorem smaller_simple : SmallerSimple b := by
  intro _ u i
  dsimp only
  intro hc
  exact (LowerFamily.tests_iff _ hc).mp (lower_models b u i hc)

end BMSZ.Theory.GoodIntegral.Actual
