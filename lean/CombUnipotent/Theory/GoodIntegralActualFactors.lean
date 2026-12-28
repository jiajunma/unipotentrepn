import CombUnipotent.Theory.ParabolicTraceFactored
import CombUnipotent.Theory.GoodIntegralActualUpperList

/-! # A fixed orbit with normalized outer measures and simple smaller quotients -/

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

open CharacterSpace.Parabolic

abbrev FactorModels (E : LocalData) :=
  ∀ {L G : Type} [_root_.Group L] [_root_.Group G] (p : CharacterSpace.Parabolic L G),
    p ∈ E.traceModels L G → FactorModel p

def realizeModels {E : LocalData} (r : FactorModels E) : Realizations E :=
  fun p h ↦ (r p h).realization

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
    (c : CycleDataAt b t h) (w : ClassicalAt b t h)
    (r : FactorModels (ordinaryList b t h c w))

def factorList : LocalData := groupList b t h c w (realizeModels r)

theorem factor_tests :
    LocalAssumptions (factorList b t h c w r) ↔
    LocalAssumptions (upperList b (factorList b t h c w r)) ∧ SmallerSimple b :=
  upper_iff b rfl

theorem factor_recover (a : LocalAssumptions (factorList b t h c w r)) :
    LocalAssumptions (combinedList b t h c) :=
  group_recover b t h c w (realizeModels r) a

variable {xs : DualPart} {s : Kind} {z : Signs} {q : DualOrbit xs (root s)}

theorem theorem_2_1_at_factors [a : LocalAssumptions (factorList b t h c w r)]
    (hz : Counting.Form xs s z)
    (d : AtOrbit b t h c q z (localProof := factor_recover b t h c w r a)) :
    Application b t h c hz d (localProof := factor_recover b t h c w r a) :=
  theorem_2_1_at_groups b t h c w (realizeModels r) hz d (a := a)

theorem theorem_2_1_at_upper [a : LocalAssumptions (upperList b (factorList b t h c w r))]
    (u : SmallerSimple b) (hz : Counting.Form xs s z)
    (d : AtOrbit b t h c q z (localProof := factor_recover b t h c w r
      ((factor_tests b t h c w r).mpr ⟨a,u⟩))) :
    Application b t h c hz d (localProof := factor_recover b t h c w r
      ((factor_tests b t h c w r).mpr ⟨a,u⟩)) :=
  theorem_2_1_at_factors b t h c w r hz d (a := (factor_tests b t h c w r).mpr ⟨a,u⟩)

end BMSZ.Theory.GoodIntegral.Actual
