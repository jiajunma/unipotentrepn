import CombUnipotent.Homogeneous.DoubleRankStandard
import CombUnipotent.Homogeneous.DoubleRankEmpty
import CombUnipotent.Analysis.IntegralCycleFamilyWeakCharacter

/-! # The two geometric inputs are the compact symbols of the two analytic tests -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Analysis.Symplectic RallisRange OrbitFibre
open Stabilizer.FamilyBounds hiding GroupOf

variable {A U S : ClassicalGroup} {b : Analysis.Kind} {xs ys : DualPart} {q : Signs}

variable {X : Type} [AddCommGroup X] [Module (Analysis.SectionTen.Moment.Poly A.V) X]
  [Module ℂ X] [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly A.V) X]
  {w : A.native.K → X →+ X} (d : A.CoverData)

def testAction (A : ClassicalGroup) {M : Type} [AddCommGroup M] [Module ℂ M]
    (v : A.native.K → M →+ M) (δ : Bool) : A.native.K → M →+ M :=
  Characters.scale (fun k ↦ choice A δ k.val) v

omit [Module (Analysis.SectionTen.Moment.Poly A.V) X]
    [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly A.V) X] in
theorem testAction_false : testAction A w false = w := by
  funext k
  apply AddMonoidHom.ext
  intro x
  exact one_smul ℂ (w k x)

omit [Module (Analysis.SectionTen.Moment.Poly A.V) X]
    [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly A.V) X] in
theorem testAction_true (S : ClassicalGroup) :
    testAction A w true =
      Characters.scale (fun k ↦ Characters.character (src S A) 1 1 (compact d.standard.line k)) w := by
  funext k
  rw [testAction,Characters.scale,Characters.scale,Characters.character_det]
  rfl

variable {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  {π : A.G →* (E →L[ℂ] E)} {F : Layers A.V E}

theorem good_testAction [ContinuousSMul ℂ E]
    (g : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F) (δ : Bool) :
    ∃ g' : Layers.Good (A.native.paths d.finite) A.native.K.subtype
        (⇑((Weak.unit A δ).twist π)) F, g'.compact = testAction A g.compact δ := by
  have hD : (A.native.paths d.finite).Doubles := fun i y ↦
    ((A.native.axes d.finite).axis i).add y y
  exact Characters.filtered g hD (Weak.unit A δ) (choice_square A δ)
    (c := fun k ↦ choice A δ k.val) (fun _ ↦ rfl)

theorem testAction_valid (hd : A.sig.kind = S.sig.kind.dual)
    (hv : Cycle.Valid (shared A) (compact d.standard.line) ys w) (δ : Bool) :
    Cycle.Valid (src S A) (compact d.standard.line) ys (testAction A w δ) := by
  have ha := symbol_change_vacuum d hd hv
  cases δ
  · rwa [testAction_false]
  rw [testAction_true d S]
  exact symbol_valid_character ha 1 1

theorem testAction_class (hd : A.sig.kind = S.sig.kind.dual)
    (hv : Cycle.Valid (shared A) (compact d.standard.line) ys w) (δ : Bool) :
    let hs := native_source_classical hd
    let hρ := src_covers d.standard.line S
    let x := associatedClass hs hρ ys w
    associatedClass hs hρ ys (testAction A w δ) =
      if δ then determinantClass hs ys x else x := by
  dsimp only
  cases δ
  · rw [testAction_false]
    rfl
  rw [testAction_true d S,associatedClass_determinant _ _ (symbol_change_vacuum d hd hv)]
  rfl

end BMSZ.Homogeneous
