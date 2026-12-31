import CombUnipotent.Theory.FinePaperClassification
import CombUnipotent.Theory.FinePaperBranch

/-! # The full packet, the actual eigenspace and the unitary induction -/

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
  [hClifford : Fact (LocalData.CliffordOn D)]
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

/-- The initial smooth representation on a trivial group is unitarizable.
The linear functional is a continuous one on the given Fréchet model. -/
theorem origin {j : Kind} {z : Signs} {u : T.A} {rows : DualPart}
    [Subsingleton (T.G j z)] (hu : C.Belongs rows j z u) : Unitarizable (T.rep j z u) := by
  have hs := hu.irr.2
  obtain ⟨R,Y,_,rfl,rfl,⟨_,_,i,_⟩,sY⟩ := hu
  have := sY.nonzero
  have : SeparatingDual ℂ Y.E := Analysis.SectionTen.Moment.separating
  obtain ⟨w,hw⟩ := exists_ne (0 : Y.E)
  obtain ⟨l,hl⟩ := SeparatingDual.exists_eq_one (R := ℂ) hw
  let f := l.comp i.e.symm.toContinuousLinearMap
  apply GoodUnitary.Fair.Occurs.unitarizable _ hs (GoodUnitary.trivial_unitary _)
  refine ⟨f,fun g x ↦ ?_,?_⟩
  · rw [Subsingleton.elim g 1,map_one,map_one]
    rfl
  intro e
  have h := DFunLike.congr_fun e (i.e w)
  change l (i.e.symm (i.e w)) = 0 at h
  rw [i.e.symm_apply_apply,hl] at h
  exact one_ne_zero h

/-- Turn an occurrence on a subgroup into a positive invariant form. -/
theorem piece_unitary {Y : Action (SpecialGroup S)} {x : T.A}
    (p : Piece v x Y) (hy : Y.Simple) (hu : Unitarizable (T.rep alt sig x)) : Unitarizable Y := by
  have h : Unitarizable (pull (specialMap v) (T.rep alt sig x)) := by
    obtain ⟨Q,hc,hp,hi⟩ := hu
    exact ⟨Q,hc,hp,fun g ↦ hi (specialMap v g)⟩
  apply GoodUnitary.Fair.Occurs.unitarizable _ hy h
  refine ⟨p.embed,p.embedding,?_⟩
  have := hy.1
  obtain ⟨x,hx⟩ := exists_ne (0 : Y.V)
  intro e
  exact hx (by rw [← p.left x,e]; exact map_zero _)

namespace BranchData
variable (k : BranchData v a) (ht : TwoOrbits (BadGroup.rows xs s) (BadGroup.kind s))
    (hw : Whole D (C.Unip (BadGroup.rows xs s) (BadGroup.kind s) (BadGroup.sign xs s))
      (BadGroup.rows xs s) (BadGroup.kind s) (BadGroup.sign xs s))

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut hATranslation
  hAFiltration hAFamilies hACartans hVogan hLinearModels hCharacterIndependent hCharacterAdditive
  hNormalizedTrace in
include ht hw in
theorem count : Connected D Classes brows alt sig .I := by
  rw [Whole,ite_eq_left ht] at hw
  obtain ⟨p,o,u,hp,⟨e⟩,hr⟩ := hw
  exact ⟨u,hp,⟨o.packetEquiv.symm.trans e⟩,hr⟩

def skew (y : Classes) : Skew v y.val :=
  FinePaper.pfaffian (k.reg y) k.action (k.det_odd ht)
    (Central.Parameters.twice (k.reg y) (k.kill y) (k.nonzero ht))

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hNormalizedTrace in
theorem projected (y : Classes) :
    (k.skew ht y).positive ∈ d.p.target.cw ∧
    k.read.trace (T.rep alt sig y.val) =
      projector d.bad d.tgt k.closed (d.p.target.trace (k.skew ht y).positive) :=
  project_positive (k.reg y) k.pfaffian k.action (k.det_odd ht)
    (Central.Parameters.twice (k.reg y) (k.kill y) (k.nonzero ht))
    (k.nonzero ht) S.add y.property.irr d.tgt k.closed (k.member _ y.property.irr.1)

def comparison (len : d.p.target.category.FiniteLength) : Partial a where
  count := count ht hw
  read := k.read
  Y y := (k.skew ht y).positive
  cw y := (k.projected ht y).1
  simple y := (k.skew ht y).simple y.property.irr
  project y := (k.projected ht y).2
  compare := k.compare ht len

omit hLinearModels in
include hw in
/-- No ordinary packet count enters here. Counting the full classes
via an oriented sheet suffices to get actual block membership. -/
theorem pieces (len : d.p.target.category.FiniteLength) (y : Classes) :
    ∃! i, Nonempty (Action.Match (d.bad.π i) (k.skew ht y).positive) := by
  obtain ⟨x,rfl⟩ := ((k.comparison ht hw len).bijective len).2 y
  let c := k.comparison ht hw len
  exact ⟨Hit.index a len x,c.matched len x,fun i hi ↦ (c.label len x i).mp hi⟩

omit hLinearModels in
include hw in
theorem selected (len : d.p.target.category.FiniteLength) (y : Classes) :
    ∃! i, i ∈ cut k.pfaffian ∧ Nonempty (Action.Match (d.bad.π i) (k.skew ht y).positive) := by
  obtain ⟨j,hj,unique⟩ := k.pieces ht hw len y
  let l := (k.skew ht y).piece y.property.irr
  let m := hj.some
  have hl : Function.LeftInverse l.project l.embed := l.left
  have h := enters (k.reg y) k.pfaffian (k.nonzero ht) S.add (k.kill y) j
    (l.embed.comp m.f) (fun g x ↦ (congrArg l.embed (m.intertwines g x)).trans (l.embedding _ _))
    (hl.injective.comp m.top.injective)
  exact ⟨j,⟨h,hj⟩,fun i hc ↦ unique i hc.2⟩

include ht hw k in
theorem full_unitary (len : d.p.target.category.FiniteLength) (hu : Unitarizable (T.rep alt (reduced brows alt sig) a.unit.val))
    (y : Classes) : Unitarizable (T.rep alt sig y.val) := by
  let c := k.comparison ht hw len
  obtain ⟨x,rfl⟩ := (c.bijective len).2 y
  have hs := (a.family.ambient.normalized (x,a.unit)).pull (c.full len x).some
  exact hs.unitary a.family.bad a.family.registered hu (c.hit len x).property.irr.2

include hw in
theorem positive_unitary (len : d.p.target.category.FiniteLength) (hu : Unitarizable (T.rep alt (reduced brows alt sig) a.unit.val))
    (y : Classes) : Unitarizable (k.skew ht y).positive :=
  piece_unitary ((k.skew ht y).piece y.property.irr) ((k.skew ht y).simple y.property.irr)
    (k.full_unitary ht hw len hu y)

include ht hw k in
theorem unitary (len : d.p.target.category.FiniteLength) [Subsingleton (T.G alt (reduced brows alt sig))] (x : L.model.U) :
    Unitarizable (a.ind x) := by
  let c := k.comparison ht hw len
  have m := (c.ordinary len x).some.symm.trans (c.matched len x).some
  have hs := TypeAPacket.matched_simple (c.ordinary len x).some (d.bad.simple _)
  exact TypeAPacket.matched_unitary m hs (k.positive_unitary ht hw len (origin a.unit.property) _)

end BranchData

namespace Length
open UnitaryLift (ShortExact)
variable {X : CharacterSpace G} {z : Signs}
    (hx : X ∈ D.characters G) (hc : X.ClosedUnderSubobjects)

/-- Half the length after restriction, evaluated on the span of finite
characters.  No choice of coordinates inside the ordinary block enters. -/
def weight (hx : X ∈ D.characters G) (hc : X.ClosedUnderSubobjects) :
    (X.test →ₗ[ℂ] ℂ) →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ (fun _ : X.Spectrum ↦ (2:ℂ)⁻¹)).comp
    (spectrum hc hx).expand.leftInverse

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hNormalizedTrace in
theorem half {U : Action G} (hu : U ∈ X.cw) (su : U.Simple) :
    weight hx hc (X.trace U) = (2:ℂ)⁻¹ := by
  let i : X.Spectrum := ⟨X.trace U,U,hu,su,rfl⟩
  let b := spectrum hc hx
  have h : b.expand (Finsupp.single i 1) = X.trace U := by
    rw [b.single,one_smul]
    exact i.property.choose_spec.2.2
  change Finsupp.linearCombination ℂ (fun _ : X.Spectrum ↦ (2:ℂ)⁻¹)
    (b.expand.leftInverse (X.trace U)) = _
  rw [← h,LinearMap.leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (b.injective hx)),Finsupp.linearCombination_single,one_smul]

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hNormalizedTrace in
theorem one {U V W : Action G} (e : ShortExact U V W)
    (hv : V ∈ X.cw) (hw : W ∈ X.cw) (su : U.Simple) (sw : W.Simple) :
    weight hx hc (X.trace V) = 1 := by
  rw [(hCharacterAdditive.out _ hx).2 _ (hc e hv) _ hv _ hw e,map_add,
    half hx hc (hc e hv) su,half hx hc hw sw]
  norm_num

variable (f : G →* T.G s z)
    (hm : ∀ y ∈ T.cw s z, pull f (T.rep s z y) ∈ X.cw)

def read (hx : X ∈ D.characters G) (hc : X.ClosedUnderSubobjects)
    (f : G →* T.G s z)
    (hm : ∀ y ∈ T.cw s z, pull f (T.rep s z y) ∈ X.cw) :
    CharacterCoordinates T s z Unit where
  dom := {Y | pull f Y ∈ X.cw}
  cw := hm _
  read Y _ := weight hx hc (X.trace (pull f Y))
  zero Y hy hz _ := by
    rw [(hCharacterAdditive.out _ hx).1 (pull f Y) hy hz,map_zero]
  add {U V i} hi e hv := by
    have hu := hc (pullExact f e) hv
    exact ⟨hu,fun _ ↦ by
      rw [(hCharacterAdditive.out _ hx).2 _ hu _ hv _
        (hm i hi.1) (pullExact f e),map_add]⟩

theorem simple {w : C.Unip xs s z →₀ ℕ} {X' : Action (T.G s z)}
    (c : CharacterCoordinates T s z Unit)
    (e : T.Factors s z X' (Finsupp.mapDomain Subtype.val w)) (hx' : X' ∈ c.dom)
    (h1 : c.read X' () = 1)
    (h2 : ∀ i : C.Unip xs s z, c.read (T.rep s z i.val) () = 1) :
    X'.Simple := by
  have he := c.on_packet e hx' ()
  rw [h1] at he
  simp only [h2,mul_one,Finsupp.sum] at he
  have hh : w.sum (fun _ n ↦ n) = 1 := by
    unfold Finsupp.sum
    exact_mod_cast he.symm
  obtain ⟨i,hi⟩ := (Finsupp.sum_eq_one_iff w).mp hh
  have m : Nonempty (Action.Match (T.rep s z i.val) X') :=
    e.simple_subobject (by rw [hi]; simp [PacketWeight.atom])
  exact TypeAPacket.matched_simple m.some i.property.irr.2

/-- Transport a positive form along the first arrow of a two-flag sequence. -/
theorem unitary {H : Type} [Group H] {Y : Action H} {W : Action G}
    {i : G →* H} {u : G →* G} (hu : Function.Surjective u)
    (e : ShortExact (pull u W) (pull i Y) W) (hw : W.Simple)
    (hy : Unitarizable Y) : Unitarizable W := by
  have hv : Unitarizable (pull i Y) := by
    obtain ⟨Q,hc,hp,hg⟩ := hy
    exact ⟨Q,hc,hp,fun g ↦ hg (i g)⟩
  have h : GoodUnitary.Fair.Occurs (pull u W) (pull i Y) := by
    have := hw.1
    obtain ⟨x,hx⟩ := exists_ne (0 : W.V)
    exact ⟨e.i,e.inc,fun he ↦ hx (e.closed.injective (by rw [he]; rfl))⟩
  obtain ⟨Q,hc,hp,hg⟩ := h.unitarizable (simplePull u hu hw) hv
  refine ⟨Q,hc,hp,fun g ↦ ?_⟩
  obtain ⟨g,rfl⟩ := hu g
  exact hg g

end Length

namespace BranchData
variable (k : BranchData v a) (ht : TwoOrbits (BadGroup.rows xs s) (BadGroup.kind s))

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut hLinearModels hNormalizedTrace in
include k ht in
theorem full_simple (x : L.model.U) (hs : (a.ind x).Simple) :
    (T.rep alt sig (a.family.ind (x,a.unit))).Simple := by
  let c := Length.read d.tgt k.closed (specialMap v) k.member
  apply Length.simple c (a.family.ambient.series (a.family.tested a.registered) (x,a.unit))
    (c.cw (a.family.cw _))
  · obtain ⟨e⟩ := (k.flag x).sequence (k.maximal x)
      ((k.det _).trans (k.det_odd ht)) (outer_position v (k.odd ht))
    exact Length.one d.tgt k.closed e (k.member _ (a.family.cw _))
      (a.member x) (simplePull _ (outer_onto _) hs) hs
  intro y
  let p := k.skew ht y
  let l := p.piece y.property.irr
  let r := l.next (outer_apply (k.odd ht))
  obtain ⟨e⟩ := quotient_pair l r (p.sum y.property.irr (k.det_odd ht))
  have h := p.simple y.property.irr
  exact Length.one d.tgt k.closed e (k.member _ y.property.irr.1)
    (k.projected ht y).1 (simplePull _ (outer_onto _) h) h

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut hNormalizedTrace in
include ht k in
theorem unitary_of_simple (hu : Unitarizable (T.rep alt (reduced brows alt sig) a.unit.val))
    (x : L.model.U) (hs : (a.ind x).Simple) :
    Unitarizable (a.ind x) ∧ Unitarizable (T.rep alt sig (a.family.ind (x,a.unit))) := by
  have hf := (a.family.ambient.normalized (x,a.unit)).unitary a.family.bad
    a.family.registered hu (k.full_simple ht x hs)
  obtain ⟨e⟩ := (k.flag x).sequence (k.maximal x)
    ((k.det _).trans (k.det_odd ht)) (outer_position v (k.odd ht))
  exact ⟨Length.unitary (outer_onto _) e hs hf,hf⟩

omit hClifford in
/-- Unitarizability for the literal single-ideal cut, without a
classification or count of representations of the full group. -/
theorem single_ideal (len : d.p.target.category.FiniteLength) [Subsingleton (T.G alt (reduced brows alt sig))]
    (hc : Connected D (cut k.pfaffian) brows alt sig .I)
    (hs : s = .C ∨ s = .D) (hn : bad xs s ≠ []) (i : cut k.pfaffian) :
    Unitarizable (d.bad.π i.val) := by
  obtain ⟨f,hf⟩ := k.prop_9_3 len hc hs hn
  obtain ⟨x,rfl⟩ := f.surjective i
  exact TypeAPacket.matched_unitary (hf x).2.1.some (d.bad.simple _)
    (k.unitary_of_simple (BadGroup.two h hs hn) (origin a.unit.property) x (hf x).1).1

end BranchData

namespace BranchData
variable (k : BranchData v a) (ht : TwoOrbits (BadGroup.rows xs s) (BadGroup.kind s))

omit hNormalizedCenter hInducedSupport hClifford hRegularCharacters hFamilyOrder hGeometricCut
  hATranslation hAFiltration hAFamilies hACartans hVogan hLinearModels hNormalizedTrace in
theorem coefficient (y : Classes) (i : P.U) :
    (k.read.coordinates d.bad d.tgt).read (T.rep alt sig y.val) i =
      if Nonempty (Action.Match (d.bad.π i) (k.skew ht y).positive) then 1 else 0 := by
  by_cases h : ∃ j, Nonempty (Action.Match (d.bad.π j) (k.skew ht y).positive)
  · obtain ⟨j,hj⟩ := h
    have e : k.read.trace (T.rep alt sig y.val) =
        d.bad.expand (Finsupp.single j 1) := by
      rw [(k.projected ht y).2,← trace_match d.tgt k.closed (d.bad.member _)
        (k.projected ht y).1 hj.some,projector_fixed d.tgt k.closed d.bad j,
        d.bad.single,one_smul]
    have he : Nonempty (Action.Match (d.bad.π i) (k.skew ht y).positive) ↔ i = j := by
      refine ⟨fun hi ↦ ?_,fun he ↦ he.symm ▸ hj⟩
      let m := hi.some.trans hj.some.symm
      exact d.bad.separate _ _ (GoodTower.equivalence m) m.intertwines
    rw [k.read.coefficient d.bad d.tgt e,Finsupp.single_apply]
    simp only [he]
  have e : k.read.trace (T.rep alt sig y.val) = d.bad.expand 0 := by
    rw [(k.projected ht y).2,
      projector_zero d.tgt k.closed d.bad (k.projected ht y).1
        ((k.skew ht y).simple y.property.irr) (not_exists.mp h),map_zero]
  rw [k.read.coefficient d.bad d.tgt e,if_neg (not_exists.mp h i)] <;> rfl

omit hClifford hRegularCharacters hFamilyOrder hGeometricCut hATranslation hAFiltration hAFamilies
  hACartans hVogan hLinearModels hNormalizedTrace in
theorem incidence (x : L.model.U) {m : P.U →₀ ℕ}
    (hm : d.p.target.Filtration d.bad.π (a.ind x) m) (i : P.U) :
    m i = (a.family.ambient.multiplicity (a.family.tested a.registered) (x,a.unit)).sum
      (fun y n ↦ if Nonempty (Action.Match (d.bad.π i) (k.skew ht y).positive) then n else 0) := by
  let c := k.read.coordinates d.bad d.tgt
  have e := c.incidence (a.family.ambient.series (a.family.tested a.registered) (x,a.unit))
    (c.cw (a.family.cw _)) i
    (fun y ↦ Nonempty (Action.Match (d.bad.π i) (k.skew ht y).positive)) (fun y ↦ k.coefficient ht y i)
  have he := (k.compare_filtered ht x hm).trans (hm.character d.tgt)
  have hi := (k.read.coefficient d.bad d.tgt he i).symm.trans e
  rw [complexify_apply] at hi
  exact_mod_cast hi

end BranchData
end BMSZ.Theory.FinePaper
