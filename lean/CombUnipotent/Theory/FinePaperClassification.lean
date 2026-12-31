import CombUnipotent.Theory.FinePaperHit

/-! # Simultaneous multiplicity-one and classification on the two groups -/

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

namespace Partial
open Hit
variable {a : PureSections C b r} (k : Partial a) (len : r.p.target.category.FiniteLength)

/-- These labels are determined by the actual positive summands and
ordinary representatives, independently of principal-series choices. -/
def packet : Set P.U := {i | ∃ y, Nonempty (Action.Match (r.bad.π i) (k.Y y))}

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem label (x : L.model.U) (j : P.U) :
    Nonempty (Action.Match (r.bad.π j) (k.Y ((k.hit len) x))) ↔ j = index a len x := by
  refine ⟨fun h ↦ ?_,fun e ↦ e.symm ▸ (k.matched len) x⟩
  let m := h.some.trans ((k.matched len) x).some.symm
  exact r.bad.separate _ _ (GoodTower.equivalence m) m.intertwines

theorem range : k.packet = Set.range (index a len) := by
  ext j
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨x,rfl⟩ := (k.bijective len).2 y
    exact ⟨x,(((k.label len) _ _).mp h).symm⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,(k.matched len) x⟩

def classes : L.model.U ≃ Classes := Equiv.ofBijective _ (k.bijective len)

def labels : L.model.U ≃ k.packet :=
  Equiv.ofBijective (fun x ↦ ⟨index a len x,(k.hit len) x,(k.matched len) x⟩)
    ⟨fun _ _ he ↦ Hit.injective a len (congrArg Subtype.val he),by
      rintro ⟨i,hi⟩
      rw [(k.range len)] at hi
      obtain ⟨x,rfl⟩ := hi
      exact ⟨x,rfl⟩⟩

include len in
theorem connected : Connected D k.packet brows alt sig .I := by
  obtain ⟨p,hp,⟨e⟩,hr⟩ := k.count
  exact ⟨p,hp,⟨(k.labels len).symm.trans ((k.classes len).trans e)⟩,hr⟩

/-- This replacement does not use the original ordinary packet, even
to assert the membership of a single ordinary constituent. -/
def sections : PureSections C b r :=
  { a with packet := k.packet, connected := (k.connected len) }

omit hRegularCharacters hFamilyOrder hGeometricCut in
theorem trace (x : L.model.U) :
    k.read.trace (T.rep alt sig ((k.hit len) x).val) = r.p.target.trace (r.bad.π (index a len x)) := by
  rw [k.project,← trace_match r.tgt k.read.closed (r.bad.member _) (k.cw _) ((k.matched len) x).some,
    projector_fixed r.tgt k.read.closed r.bad (index a len x)]

def models : PureModels C b r where
  toPureSections := (k.sections len)
  read := k.read
  restricts y := by
    obtain ⟨x,rfl⟩ := (k.bijective len).2 y
    refine ⟨Finsupp.single (index a len x) 1,?_,fun j hj ↦ ?_⟩
    · rw [r.bad.single,one_smul,(k.trace len)]
    exact Finsupp.single_eq_of_ne (fun e ↦ hj (show j ∈ k.packet from
      e.symm ▸ ((k.labels len) x).property))
  compare := k.compare

include k in
theorem single (x : L.model.U) :
    occ a len x = PacketWeight.atom (index a len x) := by
  let u := (k.models len).induction len
  have hf : r.p.target.Filtration r.bad.π (a.ind x) (u.occ x) := u.filtration x
  have he := (filtration a len x).unique r.tgt hf
  have hu := u.detector.single x
  rw [he,hu]
  have hx := (spec a len x).1
  rw [he,hu] at hx
  have hj : index a len x = (u.detector.hit x).val := by
    simpa [PacketWeight.atom] using hx
  exact congrArg PacketWeight.atom hj.symm

include k in
theorem ordinary (x : L.model.U) :
    Nonempty (Action.Match (r.bad.π (index a len x)) (a.ind x)) :=
  (filtration a len x).matched ((k.single len) x)

include k in
theorem transfer (x : L.model.U) :
    r.transfer (Finsupp.single (a.tag x) 1) = P.b.irr (index a len x) := by
  apply P.b.irr.repr.injective
  apply r.bad.injective r.tgt
  rw [← a.expansion,Module.Basis.repr_self,r.bad.single,one_smul]
  exact (trace_match r.tgt k.read.closed (r.bad.member _) (filtration a len x).member
    ((k.ordinary len) x).some).symm

theorem coefficient (y : Classes) (x : L.model.U) :
    (k.read.coordinates r.bad r.tgt).read (T.rep alt sig y.val) (index a len x) =
      if y = (k.hit len) x then 1 else 0 := by
  obtain ⟨w,rfl⟩ := (k.bijective len).2 y
  have he : k.read.trace (T.rep alt sig ((k.hit len) w).val) =
      r.bad.expand (Finsupp.single (index a len w) 1) := by rw [(k.trace len),r.bad.single,one_smul]
  rw [k.read.coefficient r.bad r.tgt he,Finsupp.single_apply]
  by_cases h : w = x
  · subst w
    simp
  · rw [ite_eq_right ((Hit.injective a len).ne (Ne.symm h)),ite_eq_right ((k.injective len).ne h)]

/-- Recover every ambient coefficient as well as the selected one. -/
theorem full_single (x : L.model.U) :
    a.family.ambient.multiplicity (a.family.tested a.registered) (x,a.unit) =
    PacketWeight.atom ((k.hit len) x) := by
  let χ := k.read.coordinates r.bad r.tgt
  have hs := a.family.ambient.series (a.family.tested a.registered) (x,a.unit)
  ext y
  obtain ⟨w,rfl⟩ := (k.bijective len).2 y
  have he : k.read.trace (T.rep alt sig (a.family.ind (x,a.unit))) =
      r.bad.expand (Finsupp.single (index a len x) 1) := by
    rw [k.compare,r.bad.single,one_smul]
    exact (trace_match r.tgt k.read.closed (r.bad.member _) (filtration a len x).member
      ((k.ordinary len) x).some).symm
  have hh := χ.coefficient hs (χ.cw (a.family.cw _)) (index a len w) ((k.hit len) w)
    (fun y ↦ (k.coefficient len) y w)
  have hi := (k.read.coefficient r.bad r.tgt he (index a len w)).symm.trans hh
  rw [Finsupp.single_apply] at hi
  rw [PacketWeight.atom,Finsupp.single_apply]
  by_cases h : w = x
  · subst w
    simp only [↓reduceIte] at hi ⊢
    exact_mod_cast hi.symm
  · rw [ite_eq_right ((k.injective len).ne h)]
    rw [ite_eq_right ((Hit.injective a len).ne h)] at hi
    exact_mod_cast hi.symm

theorem full (x : L.model.U) :
    Nonempty (Action.Match (T.rep alt sig ((k.hit len) x).val)
      (T.rep alt sig (a.family.ind (x,a.unit)))) := by
  apply (a.family.ambient.series (a.family.tested a.registered) (x,a.unit)).simple_subobject
  rw [(k.full_single len)]
  simp [PacketWeight.atom]

end Partial
end BMSZ.Theory.FinePaper
