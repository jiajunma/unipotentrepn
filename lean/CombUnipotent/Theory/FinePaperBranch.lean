import CombUnipotent.Theory.DistributionFiltered
import CombUnipotent.Theory.FinePaperIdeal

/-! # Build the ordinary packet at the chosen Pfaffian value before counting -/

noncomputable section

namespace BMSZ.Theory.FinePaper
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep
open Counting.Continuation CharacterSpace Langlands Orthogonal
open UnitaryLift (Unitarizable)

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
  {h : DualOrbit xs (root s)} {T : Tower} {C : Charts T} {L : A.Linear}
  {P : WallProduct} {q : Standards P} {b : BadModel D h L}
  {G M J : Type} [Group G] [Group M] {r : SmallStandards D q J M G}

local notation "alt" => BadGroup.kind s
local notation "sig" => BadGroup.sign xs s
local notation "brows" => BadGroup.rows xs s
local notation "Classes" => C.Unip brows alt sig

open SmoothInduction
variable {S : Stage} {d : SmallStandards D q J M (SpecialGroup S)}
    {v : Position C S (BadGroup.kind s) (BadGroup.sign xs s)} {a : PureSections C b d}

section Background
variable {R : Stage} {w : Signs} {e : Position C S s w} {l : Position C R s w}

theorem erase (e : Position C S s w) : Position C (background S) s w :=
  ⟨e.valid,e.kind,e.sign⟩

/-- A choice of predicted cycle has no effect on differentiability. -/
theorem erased (e : Position C S s w) :
    (erase e).Differentiated ↔ e.Differentiated := by
  obtain ⟨he,rfl,rfl⟩ := e
  constructor <;> intro h y hy <;> obtain ⟨j⟩ := h y hy
  all_goals
    exact ⟨{ poly := j.poly, count := j.count, complete := j.complete,
             strong := j.strong, d := j.d, derived := j.derived }⟩

theorem align (e : Position C S s w) (l : Position C R s w)
    (h : S.rows = R.rows) (d : l.Differentiated) : e.Differentiated := by
  have hs : background S = background R :=
    C.fixed (S := background S) (R := background R) e.valid l.valid h
      (e.kind.trans l.kind.symm) (e.sign.trans l.sign.symm)
  suffices ∀ m : Position C (background S) s w, m.Differentiated from (erased e).mp (this _)
  rw [hs]
  intro _
  exact (erased l).mpr d

end Background

/-- Normalised sections and the full-group central character data.
Neither a restriction summand nor a branching coefficient is prescribed. -/
structure BranchData (v : Position C S (BadGroup.kind s) (BadGroup.sign xs s))
    (a : PureSections C b d) where
  rows : S.rows = BadGroup.rows xs s
  F : Central.Parameters D S
  action : F.Action
  ideal : S.ideal = F.ideal
  pfaffian : PfaffianBlock F (SpecialGroup S).subtype d.bad
  member : ∀ y ∈ T.cw (BadGroup.kind s) (BadGroup.sign xs s),
    pull (specialMap v) (T.rep _ _ y) ∈ d.p.target.cw
  closed : d.p.target.ClosedUnderSubobjects
  stable : ∀ t : S.G, S.det t = -1 → ∀ W ∈ d.p.target.cw, pull (outer t) W ∈ d.p.target.cw
  δ : T.G (BadGroup.kind s) (BadGroup.sign xs s) →* ℂ
  det : ∀ g, δ (v.group g) = S.det g
  χ : T.G (BadGroup.kind s) (reduced (BadGroup.rows xs s) (BadGroup.kind s)
    (BadGroup.sign xs s)) →* ℂ
  flag : ∀ x, Restricted (specialMap v) (MonoidHom.id _) (a.family.linear.rep x)
    (T.rep _ _ a.unit.val) (T.rep _ _ a.unit.val)
    (T.rep _ _ (a.family.ind (x,a.unit))) (a.ind x) δ χ
  maximal : ∀ x, (flag x).Half

namespace BranchData
variable (k : BranchData v a) (ht : TwoOrbits (BadGroup.rows xs s) (BadGroup.kind s))

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
include k in
theorem regular : v.Differentiated :=
  align v a.family.pos (k.rows.trans a.family.rows.symm) (fun i hi ↦ ⟨a.family.block.reg i hi⟩)

def reg (y : Classes) : v.Regular y.val := (k.regular y.val y.property.irr.1).some

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
theorem kill (y : Classes) : (k.F.ideal : Set S.R) ⊆ annihilator (k.reg y).d := by
  have hb : C.Belongs S.rows alt sig y.val := by rw [k.rows]; exact y.property
  rw [((k.reg y).identified hb).2.2,k.ideal]

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
include ht in
theorem nonzero : k.F.χ k.F.F.w ≠ 0 := OrientedSections.nonzero v k.rows k.F ht

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
include ht k in
theorem reflection : ∃ t : S.G, S.det t = -1 :=
  Central.det_orthogonal (v.kind.trans ht.1) (by rw [k.rows]; exact ht.2.1)

def odd : S.G := (k.reflection ht).choose

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
theorem det_odd : S.det (k.odd ht) = -1 := (k.reflection ht).choose_spec

theorem lift (i : S.dirs.generators) :
    ∃ f : ℝ → SpecialGroup S, ∀ x, (f x).val = S.dirs.curve i x := by
  have h (x : ℝ) : S.det (S.dirs.curve i x) = 1 := by
    rw [← add_halves x,S.add,Orthogonal.mul,FinalTwist.square]
  exact ⟨fun x ↦ ⟨_,h x⟩,fun _ ↦ rfl⟩

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
theorem disjoint : d.bad.DisjointPull (outer (k.odd ht)) :=
  k.pfaffian.separate k.action (k.nonzero ht) (k.det_odd ht) (lift (S := S)) (outer_apply _)

def read : Reading T alt sig d.p.target :=
  ⟨specialMap v,k.member,k.closed,projector d.bad d.tgt k.closed⟩

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hNormalizedTrace in
include ht in
theorem restricts : k.read.Restricts d.bad (cut k.pfaffian) C brows :=
  fun y ↦ restrict (k.reg y) k.pfaffian k.action (k.det_odd ht) (k.nonzero ht)
    S.add (k.kill y) y.property.irr d.tgt k.closed (k.member _ y.property.irr.1)

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hNormalizedTrace in
include ht in
theorem compare_filtered (x : L.model.U) {w : P.U →₀ ℕ}
    (hw : d.p.target.Filtration d.bad.π (a.ind x) w) :
    k.read.trace (T.rep alt sig (a.family.ind (x,a.unit))) = d.p.target.trace (a.ind x) := by
  obtain ⟨u⟩ := (k.flag x).sequence (k.maximal x)
    ((k.det _).trans (k.det_odd ht)) (outer_position v (k.odd ht))
  refine d.bad.select_filtered (hCharacterAdditive.out _ d.tgt)
    (outer (k.odd ht)) (k.stable _ (k.det_odd ht)) (projector d.bad d.tgt k.closed)
    (projector_fixed d.tgt k.closed d.bad) ?_ (k.member _ (a.family.cw _)) hw u
  intro i
  exact projector_zero d.tgt k.closed d.bad
    ((k.stable _ (k.det_odd ht)) _ (d.bad.member i))
    (simplePull _ (outer_onto _) (d.bad.simple i)) (fun j ↦ k.disjoint ht j i)

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut in
include ht in
theorem compare (len : d.p.target.category.FiniteLength) (x : L.model.U) :
    k.read.trace (T.rep alt sig (a.family.ind (x,a.unit))) = d.p.target.trace (a.ind x) := by
  obtain ⟨_,hw⟩ := a.series len x
  exact k.compare_filtered ht x hw

omit hRegularCharacters hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies hACartans
  hVogan hNormalizedTrace in
include ht in
/-- The precise support assertion, before using the counting inequality. -/
theorem support (x : L.model.U) {m : P.U →₀ ℕ}
    (hm : d.p.target.Filtration d.bad.π (a.ind x) m) (i : P.U) (hi : i ∈ m.support) :
    Annihilator.ideal (k.pfaffian.d i).d = k.F.left :=
  (cut_iff k.pfaffian i).mp (k.read.support_of_sections d.bad (cut k.pfaffian)
    d.tgt a.family a.registered (x,a.unit) (k.restricts ht) (k.compare_filtered ht x hm) hm i hi)

def models (len : d.p.target.category.FiniteLength) (hc : Connected D (cut k.pfaffian) brows alt sig .I) : PureModels C b d where
  toPureSections := {a with packet := cut k.pfaffian, connected := hc}
  read := k.read
  restricts := k.restricts ht
  compare := k.compare ht len

/-- Counting 9.3 with only the count of the literal annihilator cut.
No count or restriction chart for the full orthogonal packet is needed. -/
theorem prop_9_3 (len : d.p.target.category.FiniteLength) (hc : Connected D (cut k.pfaffian) brows alt sig .I)
    (hs : s = .C ∨ s = .D) (hn : bad xs s ≠ []) :
    ∃ f : L.model.U ≃ cut k.pfaffian, ∀ x,
      (a.ind x).Simple ∧ Nonempty (Action.Match (d.bad.π (f x).val) (a.ind x)) ∧
      d.transfer (Finsupp.single (a.tag x) 1) = P.b.irr (f x).val :=
  (k.models (BadGroup.two h hs hn) len hc).prop_9_3 len

end BranchData
end BMSZ.Theory.FinePaper
