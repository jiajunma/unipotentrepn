import CombUnipotent.Howe.SeriesMembership
import CombUnipotent.Theory.StandardRealized

/-! # The singular character of each actual output before imposing the orbit cut -/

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

/-- Actual normalized inductions. The residual comparison only requires
a span. No embedding or spanning hypothesis is made on the output. -/
structure Family (u : AmbientInduction D C h z L) (a : PureSections C' u.bad r)
    (m : OrdinaryStandards r N (T.G s z)) (B : X.Block P.R) where
  method : PureSections.Method C' u.bad q J M a
  atlas : GoodTower.Atlas T
  right : B.Within D C (good xs s)
  ambient : ∀ y ∈ T.cw s z, T.rep s z y ∈ m.p.target.cw
  closed : m.p.target.ClosedUnderSubobjects
  ind : L.model.U → C.Residual xs s z → Action (T.G s z)
  member : ∀ x y, ind x y ∈ m.p.target.cw
  ordinary : ∀ x y, (m.levi (a.tag x,right.index (atlas _ _) y),ind x y) ∈ m.p.models
  iso : ∀ x y, Action.Match (T.rep s z (u.ind (x,y))) (ind x y)

namespace Family
variable (v : Family u a m B) (len : r.p.target.category.FiniteLength)

def label : L.model.U × C.Residual xs s z ↪ P.S where
  toFun t := P.join ((v.method.pure len).label t.1,v.right.index (v.atlas _ _) t.2)
  inj' := by
    intro t t' e
    obtain ⟨a,b⟩ := Prod.mk.inj (P.injective e)
    exact Prod.ext ((v.method.pure len).injective a) ((v.right.index _).injective b)

theorem trace (x : L.model.U) (y : C.Residual xs s z) :
    m.p.target.trace (v.ind x y) = m.p.target.trace (m.target.π (v.label len (x,y))) := by
  have e := m.mixed.actual (x := a.tag x) (y := v.right.index (v.atlas _ _) y)
    (V := v.ind x y) (v.ordinary x y)
  rw [m.coordinates,← v.method.basis len,(v.method.pure len).image,P.join_irr,
    Module.Basis.repr_self,m.mixed.target.single,one_smul] at e
  exact e

/-- The series is taken on the ambient representative. The comparison map
is used only to identify its trace with the trace in the induction model. -/
def identifies (t : L.model.U × C.Residual xs s z) :
    Action.Match (T.rep s z (u.ind t)) (m.target.π (v.label len t)) := by
  have ha := v.ambient _ (u.cw t)
  have hs := u.block.tower.series s z u.block.valid _ (u.cw t)
  have hl := GoodCoinvariant.Length.of_series (C := m.p.target.category) v.ambient hs
  have he := trace_match m.tgt v.closed ha (v.member _ _) (v.iso t.1 t.2)
  exact (m.target.of_simple_trace m.tgt v.closed hl ha _
    (he.trans (v.trace len t.1 t.2))).some.symm

include v len in
theorem irreducible (t : L.model.U × C.Residual xs s z) :
    T.Irr s z (u.ind t) :=
  ⟨u.cw _, TypeAPacket.matched_simple (v.identifies len t).symm (m.target.simple _)⟩

end Family
end OrdinaryStandards
end Langlands

end BMSZ.Theory
