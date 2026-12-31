import CombUnipotent.Theory.StandardOnto

/-! # Recover the full-group section comparison and read its target label -/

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

def realized : Realized u a m B where
  method := v.method
  atlas := v.atlas
  right := v.right
  whole := v.whole len e hf hc hr
  ind := v.ind
  member := v.member
  ordinary := v.ordinary
  iso := v.iso

include v len e hf hc hr in
theorem models [hClifford : Fact (LocalData.CliffordOn D)] (ht : twists (good xs s) s = 1) : StandardSections.Models u :=
  (v.realized len e hf hc hr).models len ht hc hr

/-- The character-theoretic target and the class obtained by cutting
the actual induction have the same label in the entire block. -/
theorem read (t : L.model.U × C.Residual xs s z) :
    (v.whole len e hf hc hr).index (v.atlas s z) (v.output len e t) = v.label len t :=
  ((v.whole len e hf hc hr).index_iff _ _ _).mpr ⟨v.identifies len t⟩

theorem graph (t : L.model.U × C.Residual xs s z) (b : C.Unip xs s z) :
    (v.whole len e hf hc hr).index (v.atlas s z) b = v.label len t ↔ b.val = u.ind t := by
  rw [← v.read len e hf hc hr,((v.whole len e hf hc hr).index (v.atlas s z)).injective.eq_iff]
  exact Subtype.ext_iff

end Family
end OrdinaryStandards
end Langlands

end BMSZ.Theory
