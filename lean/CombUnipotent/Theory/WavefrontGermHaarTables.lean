import CombUnipotent.Theory.WavefrontGermHaarUnique
import CombUnipotent.Theory.WavefrontGermTraceTables

/-! # The trace and compact kernel lists with no Haar decomposition input -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Actual
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open DualPart Orbit Orbit.MYD Counting Counting.BlockSigns Construction _root_.ILS
open GoodTower GoodCoinvariant GoodParameter GoodDifferential GoodOscillator
open Directional WavefrontRow
open scoped Classical ComplexConjugate

variable {D : LocalData} {M : Models} (b : Catalog D M)

variable [LocalAssumptions (core b)]
  (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (w : TestSystems b t h F)
open WavefrontRow.Incidence.Germs

def canonicalHaar : HaarSystems b t h F w :=
  fun z ↦ canonicalMeasure (F z.val).u (w z)

theorem canonical_eq (μ : HaarSystems b t h F w) : μ = canonicalHaar b t h F w :=
  funext fun z ↦ haar_unique (F z.val).u (w z) _ _

theorem canonical_iff : CompactTraces b t h F w ↔
    (∀ Q ∈ traceSet b t h F w (canonicalHaar b t h F w), Q.Valid) ∧
      (∀ Q ∈ kernelSet b t h F w (canonicalHaar b t h F w), Q.Expanded) := by
  constructor
  · intro hc
    apply (tables_iff b t h F w (canonicalHaar b t h F w)).mpr
    intro z
    obtain ⟨μ,hμ⟩ := hc z
    rw [← haar_unique (F z.val).u (w z) μ (canonicalHaar b t h F w z)]
    exact hμ
  exact fun a ↦ compact_of_tables b t h F w (canonicalHaar b t h F w) a.1 a.2

theorem formula_of_canonical
    (tr : ∀ Q ∈ traceSet b t h F w (canonicalHaar b t h F w), Q.Valid)
    (ex : ∀ Q ∈ kernelSet b t h F w (canonicalHaar b t h F w), Q.Expanded)
    (c : CharacterCycles b t h F) :
    ∀ R ∈ germSet b t h F c w, R.p.Formula :=
  formula_of_tables b t h F w (canonicalHaar b t h F w) tr ex c

end BMSZ.Theory.GoodIntegral.Actual
