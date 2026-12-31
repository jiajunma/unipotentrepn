import CombUnipotent.Theory.MixedParameterBound
import CombUnipotent.Theory.ParabolicPaper

/-! # Mixed parabolic sections on the fixed mixed target and original residual packet -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

attribute [local instance] extended_character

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
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {M : Models} (b : Catalog D M)
  (r : M.Registered) (f : Key → Bool) (k : Key)

abbrev residual :=
  (b.charts r).Residual k.xs k.s k.z

def residual_classes :
    (charts b r f).Residual k.xs k.s k.z ≃ residual b r k :=
  classes b r f k.orbit.good (reduced k.xs k.s k.z)

omit hCharacterAction hPrimitive hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder
  hGeometricCut hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels
  hCharacterIndependent hCharacterAdditive hNormalizedTrace in
/-- Outside the allowed signatures the counting problem alone suffices.
No inducing parabolic or parabolic comparison is needed. -/
theorem outside (hn : ¬Fits k.xs k.s k.z)
    (w : Whole (scope b r) ((charts b r f).Unip k.xs k.s k.z) k.xs k.s k.z) :
    ParabolicInput (scope b r) (charts b r f) k.orbit k.z where
  outside _ := w
  pure h _ := (hn h).elim
  mixed h _ := (hn h).elim

/-- The geometric target, its central ideal and its group coordinates
have already been chosen. The source uses the original good packet. -/
structure SectionData (b : Catalog D M) (r : M.Registered) (f : Key → Bool) (k : Key)
    (L : A.Linear) where
  bad : BadModel D k.orbit L
  linear : GLUnitary.Family L
  registered : linear ∈ D.linearFamilies L
  P : Submodule ℂ (model b k).base.V
  iso : Isotropic (model b k).base.space P
  dim : Module.finrank ℂ P = L.rows.sum
  ind : L.model.U × residual b r k → M.A
  cw : ∀ x, ind x ∈ M.valid k.s k.z
  sections : ∀ x, SectionInduction (charts b r f) (stage b k (f k)) k.z
    (reduced k.xs k.s k.z) linear x.1 x.2.val (ind x) (position b r f k)

structure Sections (b : Catalog D M) (r : M.Registered) (f : Key → Bool) (k : Key)
    (L : A.Linear) extends SectionData b r f k L where
  tests : (position b r f k).PrimitiveCut

namespace Sections

variable {b r f k} {L : A.Linear}

/-- Use the bounded theorem for the stable ideal before the
parabolic comparison or any use of Theorem 2.3. -/
def of_stable (v : SectionData b r f k L) (o : Second b r f k (scope b r))
    (m : StableBound b r f k) : Sections b r f k L :=
  ⟨v,cut_of_stable b r f k o m⟩

def of_frame (v : SectionData b r f k L)
    (t : frame b k (f k) ∈ D.orbitFrames (stage b k (f k))) : Sections b r f k L :=
  ⟨v,Position.PrimitiveCut.of_frame t⟩

variable (q : Sections b r f k L)
  (a : SmoothCategory (M.representatives r.stable) (b.charts r))
  (g : ConstructionModel (b.scopeData r) (b.charts r))

def source : L.model.U × (charts b r f).Residual k.xs k.s k.z ≃ L.model.U × residual b r k :=
  (Equiv.refl _).prodCongr (residual_classes b r f k)

def family : ParabolicFamily (scope b r) (charts b r f) k.orbit k.z L where
  bad := ⟨q.bad.member,q.bad.rows,q.bad.field⟩
  linear := q.linear
  registered := q.registered
  S := stage b k (f k)
  rows := rfl
  pos := position b r f k
  block := block b r f k a g q.tests
  cover := (model b k).cover
  cycles := cycles b k (f k)
  P := q.P
  iso := q.iso
  dim := q.dim
  ind x := q.ind (source x)
  cw x := q.cw (source x)
  sections x := q.sections (source x)

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hCharacterIndependent
  hCharacterAdditive hNormalizedTrace in
include q a g in
theorem fits : Fits k.xs k.s k.z := (q.family a g).fits

variable (t : (q.family a g).Registered)
  (m : Langlands.BlockData.Models (q.family a g).ambient)
include t m

omit hRegularCharacters hFamilyOrder hGeometricCut hLinearModels in
theorem input : ParabolicInput (scope b r) (charts b r f) k.orbit k.z where
  outside hn := (hn (q.fits a g)).elim
  pure _ h := (k.mixed h).elim
  mixed _ _ := ⟨L,q.family a g,t,m.comparison t⟩

theorem theorem_2_3 :
    ∃ e : L.model.U × residual b r k ≃ (charts b r f).Unip k.xs k.s k.z,
      (charts b r f).Unitarity k.xs k.s k.z ∧
      Construction.count? k.xs k.s k.z = some (Nat.card ((charts b r f).Unip k.xs k.s k.z)) ∧
      ∀ x, FromLevi k.s q.linear x.1 (M.rep k.s (reduced k.xs k.s k.z) x.2.val)
        (M.rep k.s k.z (e x).val) ∧
        Nonempty (Action.Match (M.rep k.s k.z (e x).val) (M.rep k.s k.z (q.ind x))) ∧
        (charts b r f).ac k.xs k.s k.z (q.ind x) = (charts b r f).ac k.xs k.s k.z (e x).val := by
  obtain ⟨v,hv,he⟩ := m.theorem_2_3 (construction b r f g) t
  refine ⟨(source.symm).trans (Equiv.ofBijective v hv.bijective),hv.unitary,hv.count,?_⟩
  intro x
  obtain ⟨y,rfl⟩ := (source (f := f)).surjective x
  rw [Equiv.trans_apply,Equiv.symm_apply_apply]
  exact ⟨hv.normalized y,hv.identifies y,he y⟩

theorem conclusions (o : Second b r f k (scope b r)) :
    Finite (Paper.Classes (special b r f k)) ∧
    Nat.card (Paper.Classes (special b r f k)) = Construction.count k.xs k.s k.z ∧
    ∀ X, special b r f k X → UnitaryLift.Unitarizable X :=
  (row b r f k a g o (q.input a g t m)).count_and_form

end Sections

end BMSZ.Theory.MixedParameter
