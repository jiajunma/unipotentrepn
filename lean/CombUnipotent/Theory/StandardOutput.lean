import CombUnipotent.Theory.StandardFamily

/-! # Cut after proving simplicity and separate the actual outputs -/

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

include v len in
theorem separated (t t' : L.model.U × C.Residual xs s z) :
    Nonempty (Action.Match (T.rep s z (u.ind t)) (T.rep s z (u.ind t'))) ↔ t = t' := by
  refine ⟨?_,fun h ↦ by subst h; exact ⟨.refl _⟩⟩
  rintro ⟨e⟩
  let d := ((v.identifies len t).symm.trans e).trans (v.identifies len t')
  exact (v.label len).injective (m.target.separate _ _ (GoodTower.equivalence d) d.intertwines)

include v len in
theorem belongs (e : u.Tested) (t : L.model.U × C.Residual xs s z) :
    C.Belongs xs s z (u.ind t) := by
  have hi := v.irreducible len t
  have hb := e t
  have h₀ := (u.block.reg _ (u.cw t)).belongs_iff.mpr
    ⟨hi,hb.genuine,u.block.cut _ hb hi⟩
  rwa [u.rows] at h₀

def output (e : u.Tested) : L.model.U × C.Residual xs s z ↪ C.Unip xs s z where
  toFun t := ⟨u.ind t,v.belongs len e t⟩
  inj' := by
    intro x y h
    have hj : u.ind x = u.ind y := congrArg Subtype.val h
    exact (v.separated len x y).mp (by rw [hj]; exact ⟨.refl _⟩)

end Family
end OrdinaryStandards
end Langlands

end BMSZ.Theory
