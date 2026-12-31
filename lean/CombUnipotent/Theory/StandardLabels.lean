import CombUnipotent.Theory.DistributionExact
import CombUnipotent.Theory.StandardSections

/-! # The actual simple mixed inductions and their injective ordinary labels -/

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
variable {a : PureSections C' u.bad r} (c : StandardSections u a R V N i) (len : r.p.target.category.FiniteLength)
include len

/-- Compute the ambient ordinary label before cutting to the orbit. -/
def label : L.model.U × R ↪ P.S where
  toFun t := P.join ((c.blocks len).pure.label t.1,c.right t.2)
  inj' := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (P.injective h)
    exact Prod.ext ((c.blocks len).pure.injective h₁) (c.right.injective h₂)

theorem trace (x : L.model.U) (y : R) :
    c.mixed.p.target.trace (c.ind x y) =
    c.mixed.p.target.trace (c.mixed.target.π (c.label len (x,y))) := by
  rw [c.character len,P.join_irr,Module.Basis.repr_self,c.mixed.target.single,one_smul]
  rfl

variable (hr : ∀ x y, GoodCoinvariant.Length c.mixed.p.target.category (c.ind x y))
include hr

theorem identified (t : L.model.U × R) :
    Nonempty (Action.Match (c.mixed.target.π (c.label len t)) (c.ind t.1 t.2)) :=
  c.mixed.target.of_simple_trace c.mixed.tgt c.closed (hr t.1 t.2) (c.cw _ _) _ (c.trace len _ _)

theorem irreducible (x : L.model.U) (y : R) : (c.ind x y).Simple :=
  TypeAPacket.matched_simple (c.identified len hr (x,y)).some (c.mixed.target.simple _)

theorem separated (x y : L.model.U × R) :
    Nonempty (Action.Match (c.ind x.1 x.2) (c.ind y.1 y.2)) ↔ x = y := by
  refine ⟨fun ⟨e⟩ ↦ ?_,fun h ↦ by subst y; exact ⟨.refl _⟩⟩
  let m := ((c.identified len hr x).some.trans e).trans (c.identified len hr y).some.symm
  exact (c.label len).injective
    (c.mixed.target.separate _ _ (GoodTower.equivalence m) m.intertwines)

end StandardSections
end Langlands

end BMSZ.Theory
