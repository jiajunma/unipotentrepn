import CombUnipotent.Theory.StandardProduct

/-! # Full-group normalized induction with the two actual block embeddings -/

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
variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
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

/-- Full group models on the one-sheet branch. The regular actions
can be reducible. No label for a mixed induction is part of the data. -/
structure Realized (u : AmbientInduction D C h z L) (a : PureSections C' u.bad r)
    (m : OrdinaryStandards r N (T.G s z)) (B : X.Block P.R) where
  method : PureSections.Method C' u.bad q J M a
  atlas : GoodTower.Atlas T
  right : B.Within D C (good xs s)
  whole : m.target.Within D C xs
  ind : L.model.U → C.Residual xs s z → Action (T.G s z)
  member : ∀ x y, ind x y ∈ m.p.target.cw
  ordinary : ∀ x y, (m.levi (a.tag x,right.index (atlas _ _) y),ind x y) ∈ m.p.models
  iso : ∀ x y, Action.Match (T.rep s z (u.ind (x,y))) (ind x y)

namespace Realized
variable (v : Realized u a m B)

def sections : StandardSections u a (C.Residual xs s z) (C.Unip xs s z) N
    (MonoidHom.id (T.G s z)) where
  method := v.method
  mixed := m.mixed
  coordinates := m.coordinates
  right := v.right.index (v.atlas _ _)
  view := v.whole.index (v.atlas _ _)
  member := v.whole.member
  closed := v.whole.closed
  ind := v.ind
  cw := v.member
  ordinary := v.ordinary

def direct : v.sections.Single where
  simple := v.whole.identifies (v.atlas _ _)
  actual := v.iso

variable [hNormalizedCenter : Fact (LocalData.NormalizedCenterOn D)]
  [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hClifford : Fact (LocalData.CliffordOn D)]
  [hRegularCharacters : Fact (LocalData.RegularCharactersOn D)]
  [hFamilyOrder : Fact (LocalData.FamilyOrderOn D)]
  [hGeometricCut : Fact (LocalData.GeometricCutOn D)]
  [hATranslation : Fact (LocalData.ATranslationOn D)]
  [hAFiltration : Fact (LocalData.AFiltrationOn D)]
  [hAFamilies : Fact (LocalData.AFamiliesOn D)] [hACartans : Fact (LocalData.ACartansOn D)]
  [hVogan : Fact (LocalData.VoganOn D)]

include v in
theorem models (len : r.p.target.category.FiniteLength) (ht : twists (good xs s) s = 1)
    (hc : Connected D (C.Unip xs s z) xs s z .I)
    (hr : Connected D (C.Residual xs s z) (good xs s) s (reduced xs s z) .I) :
    StandardSections.Models u :=
  .direct len v.direct ht hc hr

end Realized
end OrdinaryStandards
end Langlands

end BMSZ.Theory
