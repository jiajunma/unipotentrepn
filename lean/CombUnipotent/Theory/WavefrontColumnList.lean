import CombUnipotent.Theory.WavefrontColumnGeneral

/-! # Registration of the character models on the canonical Haar systems -/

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
  (w : TestSystems b hAtlas t h F)
open WavefrontRow.Incidence.Germs
open WavefrontRow.Incidence.Germs.Column

def testConvention : Prop :=
  ∀ z : Available b hAtlas t h F, TestConvention (base b hAtlas t h F z.val).U.dk (w z).target

def characterSet : Set CharacterModel :=
  {Q | ∃ (z : Available b hAtlas t h F) (j : NaturalAt b hAtlas t h F z),
    sourceCharacter (base b hAtlas t h F z.val) (F z.val).u z.prop (w z) (canonicalHaar b hAtlas t h F w z) j = Q ∨
    targetCharacter (base b hAtlas t h F z.val) (F z.val).u z.prop (w z) j = Q}

theorem character_image :
    CharacterModel.toNuclearModel '' characterSet b hAtlas t h F w =
      traceSet b hAtlas t h F w (canonicalHaar b hAtlas t h F w) := by
  ext Q
  constructor
  · rintro ⟨M,⟨z,j,rfl|rfl⟩,rfl⟩
    · exact ⟨z,j,Or.inl rfl⟩
    exact ⟨z,j,Or.inr rfl⟩
  rintro ⟨z,j,rfl|rfl⟩
  · exact ⟨_,⟨z,j,Or.inl rfl⟩,rfl⟩
  exact ⟨_,⟨z,j,Or.inr rfl⟩,rfl⟩

theorem formula_of_regular (test : testConvention b hAtlas t h F w)
    (tr : ∀ Q ∈ characterSet b hAtlas t h F w, Q.Valid) (c : CharacterCycles b hAtlas t h F) :
    ∀ R ∈ germSet b hAtlas t h F c w, R.p.Formula := by
  rintro _ ⟨z,f,rfl⟩
  exact regular_formula (base b hAtlas t h F z.val) (F z.val).u z.prop (w z)
    (canonicalHaar b hAtlas t h F w z) f (c.source z) (c.target z)
    ((forms b).covers z.val.p.tail) ((forms b).cycles z.val.p.tail)
    (test z) (fun j ↦ ⟨tr _ ⟨z,j,Or.inl rfl⟩,tr _ ⟨z,j,Or.inr rfl⟩⟩)

end BMSZ.Theory.GoodIntegral.Actual
