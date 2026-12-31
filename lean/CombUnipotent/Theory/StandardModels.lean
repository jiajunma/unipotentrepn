import CombUnipotent.Theory.StandardFlags

/-! # Three sheet patterns with character comparisons on the full ambient block -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation

namespace Langlands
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
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)] {xs : DualPart} {s : Kind}
    {h : DualOrbit xs (root s)} {z : Signs} {T : Tower} {C : Charts T} {L : A.Linear}
    {P : WallProduct} {q : Standards P} {e : EvaluationData q}
    {b : BadModel D h L} {I : Type} {w : L.model.U → I →₀ ℕ}
    {G M J : Type} [Group G] [Group M]
    {r : SmallStandards D q J M G}
open CharacterSpace
open scoped TensorProduct
open SmoothInduction Orthogonal
variable {u : AmbientInduction D C h z L} {T' : Tower} {C' : Charts T'}
    {R V N H : Type} [Group N] [Group H] {i : H →* T.G s z}

namespace StandardSections

/-- Ordinary section models for the three sheet patterns. The only tests
on Langlands standard families are the presentations in SmallStandards
and MixedStandards. -/
inductive Models (u : AmbientInduction D C h z L) : Prop where
  | direct {P : WallProduct} {q : Standards P} {T' : Tower} {C' : Charts T'}
      {M' G' J : Type} [Group M'] [Group G'] {st : SmallStandards D q J M' G'}
      {a₀ : PureSections C' u.bad st}
      {G M : Type} [Group G] [Group M] {i : G →* T.G s z}
      {b : StandardSections u a₀ (C.Residual xs s z) (C.Unip xs s z) M i}
      (base : st.p.target.category.FiniteLength) (d : Single b) (ht : twists (good xs s) s = 1)
      (hc : Connected D (C.Unip xs s z) xs s z .I)
      (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)
  | double {P : WallProduct} {q : Standards P} {T' : Tower} {C' : Charts T'}
      {M' G' J : Type} [Group M'] [Group G'] {st : SmallStandards D q J M' G'}
      {a₀ : PureSections C' u.bad st}
      {M : Type} [Group M] {A : Stage} {w : Position C A s z}
      {p : Sheet D (C.Unip xs s z)} {r : Sheet D (C.Residual xs s z)}
      {b : StandardSections u a₀ r.sub p.sub M (specialMap w)}
      (base : st.p.target.category.FiniteLength) (d : Both p r b base) (ht : twists (good xs s) s = 2)
      (hc : Connected D p.sub xs s z .I)
      (hr : Connected D r.sub (good xs s) s (reduced xs s z) .I)
  | oriented {P : WallProduct} {q : Standards P} {T' : Tower} {C' : Charts T'}
      {M' G' J : Type} [Group M'] [Group G'] {st : SmallStandards D q J M' G'}
      {a₀ : PureSections C' u.bad st}
      {M : Type} [Group M] {A : Stage} {w : Position C A s z}
      {p : Sheet D (C.Unip xs s z)} {a : p.system.Oriented}
      {b : StandardSections u a₀ (C.Residual xs s z) {y // a.first y} M (specialMap w)}
      (base : st.p.target.category.FiniteLength) (d : Oriented p a b base) (ht : TwoOrbits xs s)
      (hc : Connected D {y // a.first y} xs s z .I)
      (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)
      (len : ∀ x v, GoodCoinvariant.Length b.mixed.p.target.category (b.ind x v))

omit hCharacterAction hPrimitive hLinearModels in
theorem Models.blocks (d : Models u) : BlockData.Models u := by
  cases d with
  | direct base m ht hc hr => exact .direct (StandardSections.direct _ m base) ht hc hr
  | double base m ht hc hr => exact .double (StandardSections.double _ base m) ht hc hr
  | oriented base m ht hc hr len => exact .oriented (StandardSections.oriented _ base m) ht hc hr len

namespace Models
variable {Q : ParabolicFamily D C h z L} (m : Models Q.ambient)

omit hLinearModels hCharacterAction hPrimitive in
include m in
theorem comparison (ht : Q.Registered) : CharacterAgreement Q.ambient :=
  m.blocks.comparison ht

theorem theorem_2_3 (g : ConstructionModel D C) (ht : Q.Registered) :
    ∃ f, ((m.comparison ht).model g (Q.tested ht)).Conclusion f ∧
      ∀ t, C.ac xs s z (Q.ind t) = C.ac xs s z (f t).val :=
  m.blocks.theorem_2_3 g ht

end Models
end StandardSections
end Langlands

end BMSZ.Theory
