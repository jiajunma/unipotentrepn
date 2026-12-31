import CombUnipotent.Theory.StandardRecover
import CombUnipotent.CrossAction.CanonicalSurvivors

/-! # Test the image of a full-group packet on the regular parameters -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Counting.Continuation Module CharacterSpace
open scoped TensorProduct
namespace Langlands
variable {D : LocalData} [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]
  [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]
  [hNormalizedTrace : Fact (LocalData.NormalizedTraceOn D)]
    {P : WallProduct} {q : Standards P}
    {G M J N : Type} [Group G] [Group M] [Group N]
    {r : SmallStandards D q J M G}
variable {xs : DualPart} {s : Kind} {z : Signs} {h : DualOrbit xs (root s)}
    {T T' : Tower} {C : Charts T} {C' : Charts T'} {L : A.Linear}
    {u : AmbientInduction D C h z L} {a : PureSections C' u.bad r}
    {X : CharacterSpace (T.G s (reduced xs s z))} {B : X.Block P.R}
    {m : OrdinaryStandards r N (T.G s z)}

namespace OrdinaryStandards
namespace Family
variable (v : Family u a m B) (len : r.p.target.category.FiniteLength)

variable (e : u.Tested) (hf : Fits xs s z)
    (hc : Connected D (C.Unip xs s z) xs s z .I)
    (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I)

open Counting.CrossAction.Canonical

/-- Read the full regular label from the actual induction, including on
singular walls. No choice of a surviving representative is required. -/
theorem lift (t : L.model.U × C.Residual xs s z) (b : C.Unip xs s z) :
    P.t.lift ((v.whole len e hf hc hr).index (v.atlas s z) b) =
      Singular.regular P
        (P.b.lift ((v.method.pure len).label t.1),P.g.lift (v.right.index (v.atlas _ _) t.2)) ↔
    b.val = u.ind t := by
  have j : P.t.lift (v.label len t) = Singular.regular P
      (P.b.lift ((v.method.pure len).label t.1),P.g.lift (v.right.index (v.atlas _ _) t.2)) :=
    Singular.join_spec P ((v.method.pure len).label t.1,v.right.index (v.atlas _ _) t.2)
  rw [← j,P.t.lift_injective.eq_iff,v.graph len e hf hc hr]

theorem image :
    Set.range ((v.whole len e hf hc hr).index (v.atlas s z)) = Set.range (v.label len) := by
  ext i
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨t,rfl⟩ := (v.bijective len e hf hc hr).surjective b
    exact ⟨t,(v.read len e hf hc hr t).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨v.output len e t,v.read len e hf hc hr t⟩

end Family
end OrdinaryStandards
end Langlands

end BMSZ.Theory
