import CombUnipotent.Theory.WavefrontGermTop
import CombUnipotent.Theory.GoodIntegralActualFamilies

/-! # Ordinary character expansions at exactly the available flags -/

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
  (F : Choices (forms b).stages)
  (c : CharacterCycles b hAtlas t h F)
open WavefrontRow.Incidence.Germs

abbrev TestSystems := ∀ z : Available b hAtlas t h F, TraceTests (F z.val).u

variable (w : TestSystems b hAtlas t h F)

def germAt (z : Available b hAtlas t h F) (f : GoodAt b hAtlas t h F z) : ScopedCharacter :=
  rowCharacter (base b hAtlas t h F z.val) (F z.val).u z.prop f (c.source z) (c.target z)
    ((forms b).covers z.val.p.tail) ((forms b).cycles z.val.p.tail) (w z)

omit [LocalAssumptions (core D)] in
theorem germ_problem (z : Available b hAtlas t h F) (f : GoodAt b hAtlas t h F z) :
    (germAt b hAtlas t h F c w z f).J = onSections b hAtlas t h F c z f := rfl

omit [LocalAssumptions (core D)] in
theorem actual_top (z : Available b hAtlas t h F) (f : GoodAt b hAtlas t h F z)
    (ho : (germAt b hAtlas t h F c w z f).Ordinary)
    (hf : (germAt b hAtlas t h F c w z f).p.Formula) :
    WavefrontEquation (onSections b hAtlas t h F c z f) :=
  row_top (base b hAtlas t h F z.val) (F z.val).u z.prop f (c.source z) (c.target z)
    ((forms b).covers z.val.p.tail) ((forms b).cycles z.val.p.tail) (w z) ho hf

def germSet : Set ScopedCharacter :=
  {R | ∃ (z : Available b hAtlas t h F) (f : GoodAt b hAtlas t h F z), germAt b hAtlas t h F c w z f = R}

theorem family_of_germs
    (sv : ∀ R ∈ germSet b hAtlas t h F c w, R.J.SchmidVilonen)
    (ordinary : ∀ R ∈ germSet b hAtlas t h F c w, R.Ordinary)
    (formula : ∀ R ∈ germSet b hAtlas t h F c w, R.p.Formula) :
    LocalAssumptions (familyList b hAtlas t h F c) := by
  apply (family_iff b hAtlas t h F c).mpr
  intro z f
  have hm : germAt b hAtlas t h F c w z f ∈ germSet b hAtlas t h F c w := ⟨z,f,rfl⟩
  exact ⟨sv _ hm,actual_top b hAtlas t h F c w z f (ordinary _ hm) (formula _ hm)⟩

end BMSZ.Theory.GoodIntegral.Actual
