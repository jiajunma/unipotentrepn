import CombUnipotent.Theory.FinePaperProjection

/-! # The literal primitive ideal of an ordinary label, without a branching hypothesis -/

noncomputable section

namespace BMSZ.Theory.FinePaper
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep
open Counting.Continuation CharacterSpace Langlands Orthogonal

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {v : Position C S s z} {y : T.A} {t : S.G}

variable {D : LocalData} [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)] {F : Central.Parameters D S} {I : Type}
    {A : CharacterSpace (SpecialGroup S)} {b : A.Block I}
open TypeAPacket

/-- The connected-group packet cut in the ordinary block. -/
def cut (c : PfaffianBlock F (SpecialGroup S).subtype b) : Set I :=
  {i | F.left ≤ Annihilator.ideal (c.d i).d}

omit hCharacterIndependent hCharacterAdditive in
theorem cut_iff (c : PfaffianBlock F (SpecialGroup S).subtype b) (i : I) :
    i ∈ cut c ↔ Annihilator.ideal (c.d i).d = F.left := by
  have := (b.simple i).1
  exact Annihilator.maximal F.left_max

omit hCharacterIndependent hCharacterAdditive in
/-- Acting by the relation for the opposite central character gives
$2χ(w)$ on the chosen block. Multiplying by elements of the chosen
ideal brings the calculation into the known intersection. -/
theorem divide (c : PfaffianBlock F (SpecialGroup S).subtype b) (hn : F.χ F.F.w ≠ 0)
    (i : I) (h : F.ideal ≤ Annihilator.ideal (c.d i).d) : i ∈ cut c := by
  let d := (c.d i).d
  let r := Central.relation (F.F.other F.χ) F.F.w
  have hr : r ∈ F.right := Central.relation_mem (maximal_spec F.duflo (F.F.other F.χ)).2 _
  have he (x) : d r x = (2 * F.χ F.F.w) • x := by
    unfold r
    rw [Central.relation,F.F.other_w,map_sub,LinearMap.sub_apply,
      AlgHom.commutes]
    change (c.d i).d F.F.w.val x - (-F.χ F.F.w) • x = _
    rw [c.eval,neg_smul,sub_neg_eq_add,two_mul,add_smul]
  intro u hu
  refine Annihilator.mem.mpr fun x ↦ ?_
  have hx := Annihilator.divide (d := d) (I := F.left) (J := F.right) h x hr
  have hz := Annihilator.block_mem.mp hx u hu
  rw [he,map_smul] at hz
  exact (smul_eq_zero.mp hz).resolve_left (mul_ne_zero two_ne_zero hn)

omit hCharacterIndependent hCharacterAdditive in
/-- A single special-group embedding into a full class suffices. -/
theorem enters (q : v.Regular y) (c : PfaffianBlock F (SpecialGroup S).subtype b)
    (hn : F.χ F.F.w ≠ 0)
    (line : ∀ i x y, S.dirs.curve i (x+y) = S.dirs.curve i x * S.dirs.curve i y)
    (hk : (F.ideal : Set S.R) ⊆ annihilator q.d)
    (i : I) (f : (b.π i).V →L[ℂ] (T.rep s z y).V)
    (hf : ∀ g : SpecialGroup S, ∀ x, f ((b.π i).act g x) = v.action y g.val (f x))
    (hi : Function.Injective f) : i ∈ cut c := by
  apply divide c hn i
  intro r hr
  refine Annihilator.mem.mpr fun x ↦ hi ?_
  rw [derivative q (c.d i) line f hf,hk hr,map_zero]

theorem restrict (q : v.Regular y) (c : PfaffianBlock F (SpecialGroup S).subtype b)
    (a : F.Action) (ho : S.det t = -1)
    (hn : F.χ F.F.w ≠ 0)
    (line : ∀ i x y, S.dirs.curve i (x+y) = S.dirs.curve i x * S.dirs.curve i y)
    (hk : (F.ideal : Set S.R) ⊆ annihilator q.d)
    (hy : T.Irr s z y) (hx : A ∈ D.characters _) (hc : A.ClosedUnderSubobjects)
    (hm : pull (specialMap v) (T.rep s z y) ∈ A.cw) :
    ∃ w : I →₀ ℂ,
      projector b hx hc (A.trace (pull (specialMap v) (T.rep s z y))) = b.expand w ∧
      ∀ i, i ∉ cut c → w i = 0 := by
  have hj := Central.Parameters.twice q hk hn
  let p := pfaffian q a ho hj
  obtain ⟨hp,he⟩ := project_positive q c a ho hj hn line hy hx hc hm
  rw [he]
  by_cases h : ∃ j, Nonempty (Action.Match (b.π j) p.positive)
  · obtain ⟨j,⟨m⟩⟩ := h
    let l := p.piece hy
    have hl : Function.LeftInverse l.project l.embed := l.left
    have hj := enters q c hn line hk j (l.embed.comp m.f)
      (fun g x ↦ (congrArg l.embed (m.intertwines g x)).trans (l.embedding _ _))
      (hl.injective.comp m.top.injective)
    refine ⟨Finsupp.single j 1,?_,fun i hi ↦ Finsupp.single_eq_of_ne (fun e ↦ hi (e.symm ▸ hj))⟩
    rw [← trace_match hx hc (b.member j) hp m,projector_fixed hx hc b j,b.single,one_smul]
  refine ⟨0,?_,fun _ _ ↦ rfl⟩
  rw [projector_zero hx hc b hp (p.simple hy) (fun i hi ↦ h ⟨i,hi⟩),map_zero]

end BMSZ.Theory.FinePaper
