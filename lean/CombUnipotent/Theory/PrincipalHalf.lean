import CombUnipotent.Theory.DistributionFiltered
import CombUnipotent.Theory.PrincipalModels
import CombUnipotent.Theory.DistributionSelected

/-! # The determinant kernel and the chosen Pfaffian block for pure induction -/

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
variable {D : LocalData} [hATranslation : Fact (LocalData.ATranslationOn D)]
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
open Orthogonal
open SmoothInduction
local notation "alt" => BadGroup.kind s
local notation "sig" => BadGroup.sign xs s
local notation "brows" => BadGroup.rows xs s
namespace PureSections
variable {S : Stage} {d : SmallStandards D q J M (SpecialGroup S)}
    {v : Position C S (BadGroup.kind s) (BadGroup.sign xs s)} {a : PureSections C b d}

/-- A maximal isotropic flag and an irreducible summand of each
full-group restriction on one infinitesimal block. Both choices use
the same special subgroup. -/
structure Half (v : Position C S alt sig) (a : PureSections C b d) where
  rows : S.rows = brows
  t : S.G
  odd : S.det t = -1
  F : Central.Parameters D S
  action : F.Action
  line : ∀ i x y, S.dirs.curve i (x+y) = S.dirs.curve i x * S.dirs.curve i y
  pfaffian : PfaffianBlock F (SpecialGroup S).subtype d.bad
  member : ∀ y ∈ T.cw alt sig, pull (specialMap v) (T.rep alt sig y) ∈ d.p.target.cw
  closed : d.p.target.ClosedUnderSubobjects
  stable : ∀ W ∈ d.p.target.cw, pull (outer t) W ∈ d.p.target.cw
  finite : ∀ x : C.Unip brows alt sig, (T.rep alt sig x.val).FiniteType
  piece : ∀ x : C.Unip brows alt sig, ∃ j ∈ a.packet, Nonempty (Piece v x.val (d.bad.π j))
  δ : T.G alt sig →* ℂ
  det : ∀ g, δ (v.group g) = S.det g
  χ : T.G alt (reduced brows alt sig) →* ℂ
  flag : ∀ x, Restricted (specialMap v) (MonoidHom.id _) (a.family.linear.rep x)
    (T.rep alt (reduced brows alt sig) a.unit.val)
    (T.rep alt (reduced brows alt sig) a.unit.val)
    (T.rep alt sig (a.family.ind (x,a.unit))) (a.ind x) δ χ
  maximal : ∀ x, (flag x).Half

namespace Half
variable (k : Half v a)

omit hATranslation hAFiltration hAFamilies hACartans hVogan hCharacterIndependent
  hCharacterAdditive hNormalizedTrace in
include k in
theorem lift (i : S.dirs.generators) :
    ∃ f : ℝ → SpecialGroup S, ∀ x, (f x).val = S.dirs.curve i x := by
  have h (x : ℝ) : S.det (S.dirs.curve i x) = 1 := by
    rw [← add_halves x,k.line,Orthogonal.mul,FinalTwist.square]
  exact ⟨fun x ↦ ⟨_,h x⟩,fun _ ↦ rfl⟩

omit hATranslation hAFiltration hAFamilies hACartans hVogan hCharacterIndependent
  hCharacterAdditive hNormalizedTrace in
theorem disjoint (ht : TwoOrbits brows alt) : d.bad.DisjointPull (outer k.t) :=
  k.pfaffian.separate k.action (OrientedSections.nonzero v k.rows k.F ht)
    k.odd k.lift (outer_apply k.t)

def read : Reading T alt sig d.p.target :=
  ⟨specialMap v,k.member,k.closed,projector d.bad d.tgt k.closed⟩

omit hATranslation hAFiltration hAFamilies hACartans hVogan hNormalizedTrace in
theorem restricts (ht : TwoOrbits brows alt) :
    k.read.Restricts d.bad a.packet C brows := by
  intro x
  obtain ⟨j,hj,⟨p⟩⟩ := k.piece x
  obtain ⟨u⟩ := p.split (outer_apply k.t) k.odd x.property.irr (k.finite x)
    (k.disjoint ht j j)
  have hm := k.member _ x.property.irr.1
  refine ⟨Finsupp.single j 1,?_,fun i hi ↦ Finsupp.single_eq_of_ne (fun e ↦ hi (e ▸ hj))⟩
  change projector d.bad d.tgt k.closed (d.p.target.trace (pull (specialMap v) _)) = _
  rw [d.bad.single,one_smul,
    (hCharacterAdditive.out _ d.tgt).2 _ (k.closed u hm) _ hm _ (d.bad.member _) u,
    map_add,projector_zero d.tgt k.closed d.bad (k.closed u hm)
      (simplePull (outer k.t) (outer_onto _) (d.bad.simple _))
      (fun i ↦ k.disjoint ht i j),projector_fixed,zero_add]

theorem compare (len : d.p.target.category.FiniteLength) (ht : TwoOrbits brows alt) (x : L.model.U) :
    k.read.trace (T.rep alt sig (a.family.ind (x,a.unit))) =
    d.p.target.trace (a.ind x) := by
  obtain ⟨u⟩ := (k.flag x).sequence (k.maximal x)
    ((k.det _).trans k.odd) (outer_position v k.t)
  obtain ⟨w,hw⟩ := a.series len x
  refine d.bad.select_filtered (hCharacterAdditive.out _ d.tgt)
    (outer k.t) k.stable (projector d.bad d.tgt k.closed)
    (projector_fixed d.tgt k.closed d.bad) ?_ (k.member _ (a.family.cw _)) hw u
  intro i
  exact projector_zero d.tgt k.closed d.bad
    (k.stable _ (d.bad.member i))
    (simplePull _ (outer_onto _) (d.bad.simple i)) (fun j ↦ k.disjoint ht j i)

def models (len : d.p.target.category.FiniteLength) (ht : TwoOrbits brows alt) : PureModels C b d where
  toPureSections := a
  read := k.read
  restricts := k.restricts ht
  compare := k.compare len ht

end Half
end PureSections
end Langlands
