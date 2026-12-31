import CombUnipotent.Theory.GoodIntegralActualAvailable
import CombUnipotent.Theory.GoodIntegralActualMain
import CombUnipotent.Theory.GoodIntegralActualScope
import CombUnipotent.Theory.GoodIntegralCharacterDirect

/-! # Character identities on the actual families of vector sections -/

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

abbrev GoodAt (z : Available b hAtlas t h F) :=
  NativeFiltration (base b hAtlas t h F z.val) (F z.val).u z.prop

def onSections (z : Available b hAtlas t h F) (f : GoodAt b hAtlas t h F z) :=
  characterProblem (base b hAtlas t h F z.val) (F z.val).u z.prop f (c.source z) (c.target z)
    ((forms b).covers z.val.p.tail) ((forms b).cycles z.val.p.tail)

/-- Only the two character identities are requested. The family uses
the sections constructed from the preceding representation. -/
def familyList : LocalData where
  characterFamilies := {J | ∃ (z : Available b hAtlas t h F) (f : GoodAt b hAtlas t h F z),
    onSections b hAtlas t h F c z f = J}
  topFamilies := {J | ∃ (z : Available b hAtlas t h F) (f : GoodAt b hAtlas t h F z),
    onSections b hAtlas t h F c z f = J}

theorem family_iff :
    LocalData.FamilySchmidVilonenOn (familyList b hAtlas t h F c) ∧
    LocalData.TopWavefrontOn (familyList b hAtlas t h F c) ↔
    ∀ (z : Available b hAtlas t h F) (f : GoodAt b hAtlas t h F z),
      let J := onSections b hAtlas t h F c z f
      J.SchmidVilonen ∧ WavefrontEquation J := by
  constructor
  · intro w z f
    exact ⟨w.1 _ ⟨z,f,rfl⟩,w.2 _ ⟨z,f,rfl⟩⟩
  intro w
  constructor
  · rintro _ ⟨z,f,rfl⟩
    exact (w z f).1
  rintro _ ⟨z,f,rfl⟩
  exact (w z f).2

theorem family_empty :
    (familyList b hAtlas t h F c).parabolics = ∅ ∧
    (∀ S, (familyList b hAtlas t h F c).inductionFrames S = ∅) ∧
    (scope b hAtlas t h F).characterFamilies = ∅ := ⟨rfl,fun _ ↦ rfl,rfl⟩

theorem family_le (E : LocalData) :
    (familyList b hAtlas t h F c).characterFamilies ⊆ E.characterFamilies ↔
    ∀ (z : Available b hAtlas t h F) (f : GoodAt b hAtlas t h F z),
      onSections b hAtlas t h F c z f ∈ E.characterFamilies := by
  refine ⟨fun le z f ↦ le ⟨z,f,rfl⟩,?_⟩
  rintro w _ ⟨z,f,rfl⟩
  exact w z f

theorem family_inputs
    [sv : Fact (LocalData.FamilySchmidVilonenOn (familyList b hAtlas t h F c))]
    [wf : Fact (LocalData.TopWavefrontOn (familyList b hAtlas t h F c))]
    (v : ∀ z, GoodAt b hAtlas t h F z) (i : Index (forms b).stages) :
    CharacterInputs (base b hAtlas t h F i) (F i).u ((forms b).covers i.p.tail)
      ((forms b).cycles i.p.tail) := by
  apply CharacterInputs.of_problem
  intro g
  let z : Available b hAtlas t h F := ⟨i,g⟩
  exact ⟨v z,c.source z,c.target z,(family_iff b hAtlas t h F c).mp ⟨sv.out,wf.out⟩ z (v z)⟩

end BMSZ.Theory.GoodIntegral.Actual
