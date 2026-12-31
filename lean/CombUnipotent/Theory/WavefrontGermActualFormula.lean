import CombUnipotent.Theory.WavefrontGermInductionFormula

/-! # Supplying the actual normalized trace identity by compact smoothing -/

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

variable (t : LieModels b) (h : ∀ s z v, WeakCategory (b s z v))
  (F : Choices (forms b).stages)
  (c : CharacterCycles b hAtlas t h F)
open WavefrontRow.Incidence.Germs

variable (w : TestSystems b hAtlas t h F)

/-- The same Haar decomposition works at every natural character
of a fixed flag. The filtration and the real cycles do not appear. -/
def CompactTraces : Prop :=
  ∀ z : Available b hAtlas t h F, ∃ μ : ProductMeasure (F z.val).u (w z),
    ∀ j, SmoothTraces (base b hAtlas t h F z.val) (F z.val).u z.prop (w z) μ j

theorem induced_formula (tr : CompactTraces b hAtlas t h F w)
    (R : ScopedCharacter) (hr : R ∈ germSet b hAtlas t h F c w) : R.p.Formula := by
  obtain ⟨z,f,rfl⟩ := hr
  obtain ⟨μ,hμ⟩ := tr z
  exact row_formula (base b hAtlas t h F z.val) (F z.val).u z.prop (w z) μ f
    (c.source z) (c.target z) ((forms b).covers z.val.p.tail)
    ((forms b).cycles z.val.p.tail) hμ

theorem family_of_traces (tr : CompactTraces b hAtlas t h F w)
    (sv : ∀ R ∈ germSet b hAtlas t h F c w, R.J.SchmidVilonen)
    (ordinary : ∀ R ∈ germSet b hAtlas t h F c w, R.Ordinary) :
    LocalData.FamilySchmidVilonenOn (familyList b hAtlas t h F c) ∧
    LocalData.TopWavefrontOn (familyList b hAtlas t h F c) :=
  family_of_germs b hAtlas t h F c w sv ordinary (induced_formula b hAtlas t h F c w tr)

end BMSZ.Theory.GoodIntegral.Actual
