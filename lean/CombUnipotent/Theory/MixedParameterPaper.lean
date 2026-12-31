import CombUnipotent.Theory.MixedParameterBranches

/-! # The mixed row of Theorem 2.1 on the original representatives -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

variable {D : LocalData} [hCharacterAction : Fact (LocalData.CharacterActionOn D)]
  [hPrimitive : Fact (LocalData.PrimitiveOn D)]
  [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered) (f : Key → Bool) (k : Key)

abbrev scope := extendScope (b.scopeData r)

/-- In (2.2) use the stable ideal, also when the first quaternionic
chart uses one of its two maximal ideals. -/
def special : Action (M.G k.s k.z) → Prop :=
  Paper.Special (position b r f k) (M.atlas k.s k.z).cw
    (point b k (f k) (E := scope b r)).ideal

variable (a : SmoothCategory (M.representatives r.stable) (b.charts r))
  (g : ConstructionModel (b.scopeData r) (b.charts r))
  (o : Second b r f k (scope b r))
  (m : ParabolicInput (scope b r) (charts b r f) k.orbit k.z)

attribute [local instance] extended_character

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hLinearModels in
include a g o m in
theorem row : Paper.Row (scope b r) (special b r f k) (Construction.count k.xs k.s k.z) :=
  .other (chart b r f k (E := scope b r) o)
    (adjoint b k (f k) (E := scope b r)) ((category b r f a).differentiated (position b r f k))
    (construction b r f g) m (maximal b k (f k) (E := scope b r))
    (GoodTower.paper (M.representatives r.stable) k.s k.z)

variable {p : Catalog.Pairs M} {d : Components (b.charts r) (M.representatives r.stable)}
  (l : b.Local r p a d) (h₀ : (M.tensors r.stable).ZeroSpace (b.charts r))

include o m l h₀

theorem conclusions :
    Finite (Paper.Classes (special b r f k)) ∧
    Nat.card (Paper.Classes (special b r f k)) = Construction.count k.xs k.s k.z ∧
    ∀ X, special b r f k X → UnitaryLift.Unitarizable X :=
  (row b r f k a (l.model h₀) o m).count_and_form

theorem theorem_2_1 {X : Action (M.G k.s k.z)} (h : special b r f k X) :
    ∃ Q : Hermitian X.V, Continuous (fun u : X.V × X.V ↦ Q.B u.1 u.2) ∧
      Q.Definite 1 ⊤ ∧ ∀ (j : M.G k.s k.z) x y, Q.B (X.act j x) (X.act j y) = Q.B x y :=
  Paper.theorem_2_1 (row b r f k a (l.model h₀) o m) h

end BMSZ.Theory.MixedParameter
