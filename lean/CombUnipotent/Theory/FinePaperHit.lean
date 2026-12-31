import CombUnipotent.Theory.PrincipalChoice

/-! # Find a full-group class for each fine constituent before packet comparison -/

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

namespace Hit
variable (a : PureSections C b r) (len : r.p.target.category.FiniteLength)

def occ (x : L.model.U) := (a.series len x).choose

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut in
theorem filtration (x : L.model.U) : r.p.target.Filtration r.bad.π (a.ind x) (occ a len x) :=
  (a.series len x).choose_spec

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut in
theorem find (x : L.model.U) :
    ∃ i ∈ (occ a len x).support, 0 < a.compact.degree (r.bad.π i) := by
  obtain ⟨hu,hd⟩ := (a.pictures x).one
  rw [a.compact.formula (filtration a len x) hu] at hd
  by_contra! h
  have hz : (occ a len x).sum (fun i m ↦ m * a.compact.degree (r.bad.π i)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Nat.eq_zero_of_le_zero (h i hi)]
  exact Nat.zero_ne_one (hz.symm.trans hd)

def index (x : L.model.U) := (find a len x).choose

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut in
theorem spec (x : L.model.U) :
    index a len x ∈ (occ a len x).support ∧ 0 < a.compact.degree (r.bad.π (index a len x)) :=
  (find a len x).choose_spec

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut in
/-- The parameter on the full principal series already distinguishes
the chosen hits. This uses neither packet membership nor simplicity. -/
theorem factor : b.Factor (index a len) := by
  rcases a.stages with ⟨hq,_⟩|⟨B,hB,v,hv⟩
  · exact Or.inl hq
  refine Or.inr ⟨B,hB,v,fun t ↦ ?_⟩
  obtain ⟨d,hd⟩ := hv t
  obtain ⟨j,hj,he⟩ := d.fine len hd
  rw [(d.comparison len).unique ((d.comparison len).quotient_carries r.tgt (filtration a len _)
    (spec a len _).1 (spec a len _).2) hj]
  exact he

omit hNormalizedCenter hInducedSupport hRegularCharacters hFamilyOrder hGeometricCut in
theorem injective : Function.Injective (index a len) := (b.first (factor a len)).injective

end Hit

/-- An initial comparison with the full packet. It allows *all* full
classes to miss the ordinary block. The chosen positive summands are
concrete representations, with no ordinary coordinates assigned yet. -/
structure Partial (a : PureSections C b r) where
  count : Connected D (C.Unip (BadGroup.rows xs s) (BadGroup.kind s) (BadGroup.sign xs s))
    (BadGroup.rows xs s) (BadGroup.kind s) (BadGroup.sign xs s) .I
  read : Reading T (BadGroup.kind s) (BadGroup.sign xs s) r.p.target
  Y : C.Unip (BadGroup.rows xs s) (BadGroup.kind s) (BadGroup.sign xs s) → Action G
  cw : ∀ y, Y y ∈ r.p.target.cw
  simple : ∀ y, (Y y).Simple
  project : ∀ y : C.Unip (BadGroup.rows xs s) (BadGroup.kind s) (BadGroup.sign xs s),
    read.trace (T.rep _ _ y.val) =
    projector r.bad r.tgt read.closed (r.p.target.trace (Y y))
  compare : ∀ x : L.model.U, read.trace (T.rep _ _ (a.family.ind (x,a.unit))) = r.p.target.trace (a.ind x)

namespace Partial
open Hit
variable {a : PureSections C b r} (k : Partial a) (len : r.p.target.category.FiniteLength)

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem occurs (x : L.model.U) :
    ∃ y, Nonempty (Action.Match (r.bad.π (index a len x)) (k.Y y)) := by
  by_contra hbad
  have hn := not_exists.mp hbad
  apply Finsupp.mem_support_iff.mp (spec a len x).1
  apply k.read.excludes r.tgt a.family.block (a.family.cw (x,a.unit)) (a.family.tested a.registered _)
    (k.compare x) (filtration a len x)
  have hz (y : Classes) : k.read.trace (T.rep alt sig y.val) = r.bad.expand 0 ∨
      ∃ j, j ≠ index a len x ∧ k.read.trace (T.rep alt sig y.val) = r.bad.expand (Finsupp.single j 1) := by
    rw [k.project]
    by_cases hm : ∃ j, Nonempty (Action.Match (r.bad.π j) (k.Y y))
    · obtain ⟨j,hj⟩ := hm
      have he := trace_match r.tgt k.read.closed (r.bad.member _) (k.cw y) hj.some
      exact .inr ⟨j,fun e ↦ hn y (e ▸ hj),by rw [← he,projector_fixed r.tgt k.read.closed r.bad j,r.bad.single,one_smul]⟩
    left
    rw [projector_zero r.tgt k.read.closed r.bad (k.cw y) (k.simple y)
      (fun i hi ↦ hm ⟨i,hi⟩),map_zero]
  rw [a.family.rows]
  intro y
  rcases hz y with h|⟨j,hj,h⟩
  · exact k.read.coefficient r.bad r.tgt h _
  exact (k.read.coefficient r.bad r.tgt h _).trans (Finsupp.single_eq_of_ne (Ne.symm hj))

def hit (x : L.model.U) : Classes := ((k.occurs len) x).choose

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem matched (x : L.model.U) :
    Nonempty (Action.Match (r.bad.π (index a len x)) (k.Y ((k.hit len) x))) :=
  ((k.occurs len) x).choose_spec

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem injective : Function.Injective (k.hit len) := by
  intro x y h
  have m := (k.matched len) x
  rw [h] at m
  let e := m.some.trans ((k.matched len) y).some.symm
  exact Hit.injective a len (r.bad.separate _ _ (GoodTower.equivalence e) e.intertwines)

/-- The packet count now forces every positive summand into the
ordinary block. No comparison of their associated varieties is used. -/
theorem bijective : Function.Bijective (k.hit len) := by
  have := k.count.finite
  exact Counting.prop_9_3 h (k.hit len) (k.injective len) (Nat.card_congr b.gl) (BadGroup.upper h k.count)

end Partial
end BMSZ.Theory.FinePaper
