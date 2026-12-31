import CombUnipotent.Theory.FinePaperUnitary

/-! # From completeness on the ordinary block to the full classification -/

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
  [hVogan : Fact (LocalData.VoganOn D)] [hLinearModels : Fact (LocalData.LinearModelsOn D)]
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

namespace BranchData
variable (k : BranchData v a) (ht : TwoOrbits (BadGroup.rows xs s) (BadGroup.kind s))

/-- A character spanning condition at the given infinitesimal character.
No annihilator cut or full group parameter occurs in it. -/
def Spans : Prop :=
  ∀ X ∈ d.p.target.cw, X.Simple → ∀ j : Differential S (SpecialGroup S).subtype X,
    TypeAPacket.Over k.F.χ (Annihilator.ideal j.d) →
    ∃ w, d.p.target.trace X = d.bad.expand w

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hLinearModels hCharacterIndependent hNormalizedTrace in
/-- In the usual realization the ordinary chart consists of all objects
at the central character. Only the inclusion on simples is used. -/
theorem spans_of_chart (chart : d.bad.Chart)
    (hχ : ∀ X ∈ d.p.target.cw, X.Simple → ∀ j : Differential S (SpecialGroup S).subtype X,
      TypeAPacket.Over k.F.χ (Annihilator.ideal j.d) → X ∈ chart.objects) : k.Spans := by
  intro X hm hs j hj
  obtain ⟨i,⟨m⟩⟩ := chart.label X (hχ X hm hs j hj) hs
  refine ⟨Finsupp.single i 1,?_⟩
  rw [d.bad.single,one_smul]
  exact trace_match d.tgt k.closed hm (d.bad.member i) m

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hLinearModels hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
theorem stable_plus (y : Classes) (r : S.R)
    (x : (T.rep alt sig y.val).V) (hx : x ∈ (k.skew ht y).plus) :
    (k.reg y).d r x ∈ (k.skew ht y).plus := by
  let p := k.skew ht y
  have commute : k.F.F.w.val * r = r * k.F.F.w.val :=
    (Subalgebra.mem_center_iff.mp k.F.F.w.property r).symm
  have hx' := (p.fixed x).mp hx
  rw [p.fixed]
  calc
    _ = (k.F.χ k.F.F.w)⁻¹ • (k.reg y).d (k.F.F.w.val * r) x := by rw [map_mul] <;> rfl
    _ = (k.reg y).d r (p.J x) := by
      rw [commute,map_mul]
      exact (map_smul ((k.reg y).d r) (k.F.χ k.F.F.w)⁻¹
        ((k.reg y).d k.F.F.w.val x)).symm
    _ = _ := by rw [hx']

def onPlus (y : Classes) : S.R →ₐ[ℂ] Module.End ℂ (k.skew ht y).positive.V where
  toFun r := ((k.reg y).d r).restrict (k.stable_plus ht y r)
  map_one' := LinearMap.ext fun x ↦ Subtype.ext (by
    change (k.reg y).d 1 x.val = x.val
    rw [map_one] <;> rfl)
  map_zero' := LinearMap.ext fun x ↦ Subtype.ext (by
    change (k.reg y).d 0 x.val = 0
    rw [map_zero] <;> rfl)
  map_mul' r t := LinearMap.ext fun x ↦ Subtype.ext (by
    change (k.reg y).d (r*t) x.val = (k.reg y).d r ((k.reg y).d t x.val)
    rw [map_mul] <;> rfl)
  map_add' r t := LinearMap.ext fun x ↦ Subtype.ext (by
    change (k.reg y).d (r+t) x.val = (k.reg y).d r x.val + (k.reg y).d t x.val
    rw [map_add] <;> rfl)
  commutes' c := LinearMap.ext fun x ↦ Subtype.ext (by
    change (k.reg y).d (algebraMap ℂ S.R c) x.val = c • x.val
    rw [AlgHom.commutes] <;> rfl)

def diff (y : Classes) :
    Differential S (SpecialGroup S).subtype (k.skew ht y).positive where
  d := k.onPlus ht y
  dual := by
    have := (k.reg y).poly
    change SeparatingDual ℂ (k.skew ht y).plus
    exact Analysis.SectionTen.Moment.separating
  compat i f hf x l := by
    let p := (k.skew ht y).piece y.property.irr
    have he (u) : (l.comp p.project) (v.action y.val (S.dirs.curve i u) (p.embed x)) =
        l ((k.skew ht y).positive.act (f u) x) := by
      rw [← hf u,ContinuousLinearMap.comp_apply]
      exact congrArg l ((congrArg p.project (p.embedding (f u) x).symm).trans (p.left _))
    have h := (k.reg y).derived i (p.embed x) (l.comp p.project)
    have hh : (k.reg y).d i (p.embed x) = p.embed (k.onPlus ht y i x) := rfl
    simp only [he] at h
    simpa only [hh,ContinuousLinearMap.comp_apply,p.left] using h

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hLinearModels hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
theorem central (y : Classes) :
    TypeAPacket.Over k.F.χ (Annihilator.ideal (k.diff ht y).d) := by
  apply k.F.F.over
  · intro z
    exact Annihilator.mem.mpr fun x ↦ Subtype.ext
      (k.kill y (k.F.F.contains k.F.duflo k.F.χ z) x.val)
  apply Annihilator.mem.mpr
  intro x
  apply Subtype.ext
  change (k.reg y).d (Central.relation k.F.χ k.F.F.w) x.val = 0
  rw [Central.relation,map_sub,LinearMap.sub_apply,AlgHom.commutes,sub_eq_zero]
  have he := ((k.skew ht y).fixed _).mp x.prop
  change (k.F.χ k.F.F.w)⁻¹ • (k.reg y).d k.F.F.w.val x.val = x.val at he
  exact (inv_smul_eq_iff₀ (k.nonzero ht)).mp he

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hLinearModels hNormalizedTrace in
/-- Membership in the ordinary list now follows from spanning the
infinitesimal block, before comparing cardinalities. -/
theorem in_block (hc : k.Spans) (y : Classes) :
    ∃ i : cut k.pfaffian, Nonempty (Action.Match (d.bad.π i.val) (k.skew ht y).positive) := by
  let p := k.skew ht y
  have hs := p.simple y.property.irr
  have hm := (k.projected ht y).1
  obtain ⟨w,hw⟩ := hc _ hm hs (k.diff ht y) (k.central ht y)
  have hi := d.bad.outside_simple d.tgt k.closed hm hs
  have hi' : ∃ i, d.p.target.trace (d.bad.π i) = d.p.target.trace p.positive := by
    by_contra hn
    rw [ite_eq_right hn,hw,d.bad.outside_expand d.tgt k.closed] at hi
    exact zero_ne_one hi
  obtain ⟨i,hi⟩ := hi'
  obtain ⟨m⟩ := simple_match d.tgt (d.bad.member _) hm (d.bad.simple _) hs hi
  let l := p.piece y.property.irr
  have hl : Function.LeftInverse l.project l.embed := l.left
  have h := enters (k.reg y) k.pfaffian (k.nonzero ht) S.add (k.kill y) i
    (l.embed.comp m.f) (fun g x ↦ (congrArg l.embed (m.intertwines g x)).trans (l.embedding _ _))
    (hl.injective.comp m.top.injective)
  exact ⟨⟨i,h⟩,⟨m⟩⟩

end BranchData

namespace BranchData
variable (k : BranchData v a) (ht : TwoOrbits (BadGroup.rows xs s) (BadGroup.kind s))
    (f : C.Unip (BadGroup.rows xs s) (BadGroup.kind s) (BadGroup.sign xs s) →
      cut k.pfaffian)
    (hf : ∀ y, Nonempty (Action.Match (d.bad.π (f y).val) (k.skew ht y).positive))

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hLinearModels hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
include ht hf in
theorem unique_above (hd : ∀ x y : Classes, x ≠ y → Separated v x.val y.val) :
    Function.Injective f := by
  intro x y he
  have hm := hf x
  rw [he] at hm
  let m := hm.some.symm.trans (hf y).some
  let l := (k.skew ht x).piece x.property.irr
  let r := (k.skew ht y).piece y.property.irr
  let u := r.embed.comp (m.f.comp l.project)
  have hu : Orthogonal.Even v u := by
    intro g hg w
    let t : SpecialGroup S := ⟨g,hg⟩
    change r.embed (m.f (l.project (v.action x.val t.val w))) =
      v.action y.val t.val (r.embed (m.f (l.project w)))
    rw [l.projection,m.intertwines,r.embedding]
  have hn : u ≠ 0 := by
    have := l.nonzero
    obtain ⟨w,hw⟩ := exists_ne (0 : (k.skew ht x).positive.V)
    intro hz
    have h := DFunLike.congr_fun hz (l.embed w)
    change r.embed (m.f (l.project (l.embed w))) = 0 at h
    rw [l.left] at h
    have hr : Function.LeftInverse r.project r.embed := r.left
    exact hw ((hr.injective.comp m.top.injective) (h.trans (map_zero (r.embed.comp m.f)).symm))
  by_contra hxy
  exact no_fixed (hd x y hxy) ⟨u,hu,hn⟩
    ⟨Central.Parameters.iso (k.reg y) (k.kill y) (k.nonzero ht),
      Central.Parameters.twisted (k.reg y) k.action⟩

omit hLinearModels in
include ht hf in
theorem all_below (len : d.p.target.category.FiniteLength) (hc : Connected D (cut k.pfaffian) brows alt sig .I) :
    Function.Surjective f := by
  obtain ⟨w,hw⟩ := (k.models ht len hc).prop_9_3 len
  intro i
  obtain ⟨x,rfl⟩ := w.surjective i
  by_contra! hn
  let c := k.read.coordinates d.bad d.tgt
  have hy (y : Classes) :
      c.read (T.rep alt sig y.val) (w x).val = 0 := by
    have he : k.read.trace (T.rep alt sig y.val) =
        d.bad.expand (Finsupp.single (f y).val 1) := by
      rw [(k.projected ht y).2,← trace_match d.tgt k.closed (d.bad.member _)
        (k.projected ht y).1 (hf y).some,projector_fixed d.tgt k.closed d.bad _,d.bad.single,one_smul]
    exact (k.read.coefficient d.bad d.tgt he _).trans
      (Finsupp.single_eq_of_ne (fun e ↦ hn y (Subtype.ext e.symm)))
  have he : k.read.trace (T.rep alt sig (a.family.ind (x,a.unit))) =
      d.bad.expand (Finsupp.single (w x).val 1) := by
    rw [k.compare ht len,d.bad.single,one_smul]
    exact (trace_match d.tgt k.closed (d.bad.member _) (a.member x)
      (hw x).2.1.some).symm
  have hz := c.outside (a.family.ambient.series (a.family.tested a.registered) (x,a.unit))
    (c.cw (a.family.cw _)) _ hy
  have hi := (k.read.coefficient d.bad d.tgt he (w x).val).symm.trans hz
  rw [Finsupp.single_eq_same] at hi
  exact one_ne_zero hi

omit hLinearModels in
include ht in
/-- The same count on one connected branch gives the full bijection
if the ordinary infinitesimal block spans and the full parameters
represent distinct simple classes. -/
theorem correspond (len : d.p.target.category.FiniteLength) (hc : Connected D (cut k.pfaffian) brows alt sig .I)
    (hs : k.Spans) (hd : ∀ x y : Classes, x ≠ y → Separated v x.val y.val) :
    ∃ g : Classes ≃ cut k.pfaffian, ∀ y,
      Nonempty (Action.Match (d.bad.π (g y).val) (k.skew ht y).positive) := by
  choose g hg using k.in_block ht hs
  exact ⟨Equiv.ofBijective g ⟨k.unique_above ht g hg hd,k.all_below ht g hg len hc⟩,hg⟩

include ht in
def via_block (len : d.p.target.category.FiniteLength) (hc : Connected D (cut k.pfaffian) brows alt sig .I)
    (hs : k.Spans) (hd : ∀ x y : Classes, x ≠ y → Separated v x.val y.val) : Partial a where
  count := by
    obtain ⟨g,_⟩ := k.correspond ht len hc hs hd
    obtain ⟨p,hp,⟨e⟩,hr⟩ := hc
    exact ⟨p,hp,⟨g.trans e⟩,hr⟩
  read := k.read
  Y y := (k.skew ht y).positive
  cw y := (k.projected ht y).1
  simple y := (k.skew ht y).simple y.property.irr
  project y := (k.projected ht y).2
  compare := k.compare ht len

theorem both (len : d.p.target.category.FiniteLength) [Subsingleton (T.G alt (reduced brows alt sig))]
    (hc : Connected D (cut k.pfaffian) brows alt sig .I)
    (hs : k.Spans) (hd : ∀ x y : Classes, x ≠ y → Separated v x.val y.val)
    (hcd : s = .C ∨ s = .D) (hn : bad xs s ≠ []) :
    ∃ g : L.model.U ≃ Classes, ∃ e : Classes ≃ cut k.pfaffian, ∀ x,
      Nonempty (Action.Match (T.rep alt sig (g x).val)
        (T.rep alt sig (a.family.ind (x,a.unit)))) ∧
      Nonempty (Action.Match (d.bad.π (e (g x)).val) (a.ind x)) ∧
      d.transfer (Finsupp.single (a.tag x) 1) = P.b.irr (e (g x)).val ∧
      Unitarizable (d.bad.π (e (g x)).val) ∧ Unitarizable (T.rep alt sig (g x).val) := by
  have t := BadGroup.two h hcd hn
  let p := k.via_block t len hc hs hd
  obtain ⟨e,he⟩ := k.correspond t len hc hs hd
  refine ⟨p.classes len,e,fun x ↦ ⟨p.full len x,?_,?_,k.single_ideal len hc hcd hn _,?_⟩⟩
  · change Nonempty (Action.Match (d.bad.π (e (p.hit len x)).val) (a.ind x))
    rw [(p.label len x _).mp (he (p.hit len x))]
    exact p.ordinary len x
  · change d.transfer (Finsupp.single (a.tag x) 1) = P.b.irr (e (p.hit len x)).val
    rw [(p.label len x _).mp (he (p.hit len x))]
    exact p.transfer len x
  · have h := (a.family.ambient.normalized (x,a.unit)).pull (p.full len x).some
    exact h.unitary a.family.bad a.family.registered (origin a.unit.property)
      (p.hit len x).property.irr.2

end BranchData
end BMSZ.Theory.FinePaper
