import CombUnipotent.Theory.WavefrontVerticalOrdinary
import CombUnipotent.Theory.WavefrontColumnTestSystems

/-! # Localized ordinary character germs on the registered flags -/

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
open WavefrontRow.Incidence.Germs
open WavefrontRow.Incidence.Germs.Column

variable {b t h F} (w : ClassicalSystems b t h F)
    (c : CharacterCycles b t h F)

theorem ClassicalSystems.ordinary
    (tr : ∀ Q ∈ characterSet b t h F w.tests, Q.Valid)
    (exp : ∀ R ∈ germSet b t h F c w.tests, R.Expansions) :
    ∀ R ∈ germSet b t h F c w.tests, R.Ordinary := by
  rintro _ ⟨z,f,rfl⟩
  exact ordinary_of_source_character (base b t h F z.val) (F z.val).u z.prop (w.tests z)
    (canonicalHaar b t h F w.tests z) f (c.source z) (c.target z)
    ((forms b).covers z.val.p.tail) ((forms b).cycles z.val.p.tail)
    (fun φ ↦ φ.prop.1) (fun j ↦ tr _ ⟨z,j,Or.inl rfl⟩) (exp _ ⟨z,f,rfl⟩)

theorem ClassicalSystems.family
    (tr : ∀ Q ∈ characterSet b t h F w.tests, Q.Valid)
    (sv : ∀ R ∈ germSet b t h F c w.tests, R.J.SchmidVilonen)
    (exp : ∀ R ∈ germSet b t h F c w.tests, R.Expansions) :
    LocalAssumptions (familyList b t h F c) :=
  family_of_germs b t h F c w.tests sv (w.ordinary c tr exp) (w.formula tr c)

end BMSZ.Theory.GoodIntegral.Actual
