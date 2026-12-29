import CombUnipotent.Theory.WavefrontColumnTestTerm
import CombUnipotent.Theory.WavefrontColumnList

/-! # Canonical test functions on all selected source and target groups -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

structure ClassicalSystem where
  source : ClassicalTests (Levi u)
  target : ClassicalTests U.G
  dn : Measure u.frame.native.par.N := radicalHaar u
  haar : dn.IsHaarMeasure := by infer_instance

def ClassicalSystem.tests (w : ClassicalSystem u) : TraceTests u :=
  let : w.dn.IsHaarMeasure := w.haar
  canonicalTests u w.dn w.source w.target

theorem ClassicalSystem.convention (w : ClassicalSystem u) :
    TestConvention U.dk (w.tests u).target :=
  native_convention u w.target

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
end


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

variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
open WavefrontRow.Incidence.Germs
open WavefrontRow.Incidence.Germs.Column

/-- The two single-group character theories and a Haar measure on the
radical determine all test spaces and their normalized constant terms. -/
abbrev ClassicalSystems := ∀ z : Available b hAtlas t h F, ClassicalSystem (F z.val).u

variable {b hAtlas t h F} (w : ClassicalSystems b hAtlas t h F)

def ClassicalSystems.tests : TestSystems b hAtlas t h F :=
  fun z ↦ (w z).tests _

theorem ClassicalSystems.convention : testConvention b hAtlas t h F w.tests :=
  fun z ↦ (w z).convention _

theorem ClassicalSystems.formula
    (tr : ∀ Q ∈ characterSet b hAtlas t h F w.tests, Q.Valid) (c : CharacterCycles b hAtlas t h F) :
    ∀ R ∈ germSet b hAtlas t h F c w.tests, R.p.Formula :=
  formula_of_regular b hAtlas t h F w.tests w.convention tr c

end BMSZ.Theory.GoodIntegral.Actual
