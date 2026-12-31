import CombUnipotent.Theory.StandardSections

/-! # Restriction for the three ordinary mixed induction models -/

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
  [hClifford : Fact (LocalData.CliffordOn D)]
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
variable {a : PureSections C' u.bad r} {S : Stage} {w : Position C S s z}
    {p : Sheet D (C.Unip xs s z)} {o : p.system.Oriented}
    {j : Sheet D (C.Residual xs s z)}

section
variable (c : StandardSections u a (C.Residual xs s z) (C.Unip xs s z) N i)

structure Single (c : StandardSections u a (C.Residual xs s z) (C.Unip xs s z) N i) where
  simple : ∀ x : C.Unip xs s z,
    Action.Match (pull i (T.rep s z x.val)) (c.mixed.target.π (c.view x))
  actual : ∀ x y, Action.Match (pull i (T.rep s z (u.ind (x,y)))) (c.ind x y)

def direct (d : Single c) (len : r.p.target.category.FiniteLength) : (c.blocks len).Direct where
  simple := d.simple
  model := c.model len
  actual := d.actual

end

section

structure Oriented (p : Sheet D (C.Unip xs s z)) (o : p.system.Oriented)
    (c : StandardSections u a (C.Residual xs s z) {y // o.first y} N (specialMap w))
    (len : r.p.target.category.FiniteLength) where
  target : (c.blocks len).Selected w p o
  stable : ∀ W ∈ c.mixed.p.target.cw, pull (outer target.t) W ∈ c.mixed.p.target.cw
  flag : ∀ x y, Restricted (specialMap w) (MonoidHom.id _) (u.linear.rep x)
    (T.rep s (reduced xs s z) y.val) (T.rep s (reduced xs s z) y.val)
    (T.rep s z (u.ind (x,y))) (c.ind x y) (BlockData.fullDet w) 1
  half : ∀ x y, (flag x y).Half

def oriented (c : StandardSections u a (C.Residual xs s z) {y // o.first y} N (specialMap w))
    (len : r.p.target.category.FiniteLength) (d : Oriented p o c len) : (c.blocks len).HalfFlag p o where
  target := d.target
  stable := d.stable
  ind := c.model len
  flag := d.flag
  half := d.half

end

/-- The odd component may exchange two residual labels. The individual
input is just a summand and a change of variables on its conjugate. -/
structure Both (p : Sheet D (C.Unip xs s z)) (j : Sheet D (C.Residual xs s z))
    (c : StandardSections u a j.sub p.sub N (specialMap w))
    (len : r.p.target.category.FiniteLength) where
  target : (c.blocks len).Summands w p
  det : DetSections u p j
  Z : Stage
  pos : Position C Z s (reduced xs s z)
  t : Z.G
  odd : Z.det t = -1
  real : ∀ g, det.χ (pos.group g) = Z.det g
  finite : ∀ v : C.Residual xs s z, (T.rep s (reduced xs s z) v.val).FiniteType
  ρ : j.sub → Action (SpecialGroup Z)
  mate : ∀ y, Action.Match (pull (outer t) (ρ y)) (ρ (j.system.conj y))
  choice : ∀ v : C.Residual xs s z, ∃ y, j.system.lies v y ∧
    Nonempty (Piece pos v.val (ρ y))
  flag : ∀ x v y, j.system.lies v y →
    Restricted (specialMap w) (specialMap pos) (u.linear.rep x)
      (T.rep s (reduced xs s z) v.val) (ρ y)
      (T.rep s z (u.ind (x,v))) (c.ind x y) det.δ det.χ

def double (c : StandardSections u a j.sub p.sub N (specialMap w))
    (len : r.p.target.category.FiniteLength) (d : Both p j c len) : (c.blocks len).Double p j where
  target := d.target
  det := d.det
  Z := d.Z
  pos := d.pos
  t := d.t
  odd := d.odd
  real := d.real
  finite := d.finite
  ρ := d.ρ
  mate := d.mate
  choice := d.choice
  ind := c.model len
  flag := d.flag

end StandardSections
end Langlands

end BMSZ.Theory
