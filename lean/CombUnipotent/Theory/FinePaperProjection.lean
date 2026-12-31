import CombUnipotent.Theory.FinePaperPiece
import CombUnipotent.Theory.PrincipalChoice

/-! # Select the positive Pfaffian eigenspace in an ordinary block -/

noncomputable section

namespace BMSZ.Theory.FinePaper
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep
open Counting.Continuation CharacterSpace Langlands Orthogonal

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {v : Position C S s z} {y : T.A} {t : S.G}

open UnitaryLift (ShortExact)

theorem quotient_pair {X Y : Action (SpecialGroup S)} (p : Piece v y X) (r : Piece v y Y)
    (h : ∀ x, p.P x + r.P x = x) :
    Nonempty (ShortExact Y (pull (specialMap v) (T.rep s z y)) X) := by
  have hl : Function.LeftInverse r.project r.embed := r.left
  refine ⟨r.embed,p.project,r.embedding,p.projection,
    hl.isClosedEmbedding r.project.continuous r.embed.continuous,
    p.openProjection,fun x ↦ ⟨p.embed x,p.left x⟩,?_⟩
  ext x
  change p.project x = 0 ↔ ∃ w, r.embed w = x
  constructor
  · intro hx
    have he := h x
    change p.embed (p.project x) + r.P x = x at he
    rw [hx,map_zero,zero_add] at he
    exact ⟨r.project x,he⟩
  · rintro ⟨w,rfl⟩
    have he := h (r.embed w)
    rw [show r.P (r.embed w) = r.embed w from congrArg r.embed (r.left w),add_eq_right] at he
    exact (p.left _).symm.trans ((congrArg p.project he).trans (map_zero _))

theorem Skew.sum (p : Skew v y) (hy : T.Irr s z y) (ht : S.det t = -1) (x) :
    (p.piece hy).P x + ((p.piece hy).next (outer_apply t)).P x = x := by
  rw [Piece.next_P,other_apply,inv_inv]
  change p.proj x + v.action y t⁻¹ (p.proj (v.action y t x)) = x
  rw [p.proj_odd ht,← act_mul,inv_mul_cancel,act_one]
  abel

variable {D : LocalData} {F : Central.Parameters D S} {I : Type}
    {A : CharacterSpace (SpecialGroup S)} {b : A.Block I}

def pfaffian (q : v.Regular y) (a : F.Action) (ho : S.det t = -1)
    (hj : Function.Involutive (F.involution q)) : Skew v y where
  J := F.involution q
  twice := hj
  even g hg x := by
    have he := Central.Parameters.twisted q a g x
    rw [show Central.det S g = 1 from hg,one_smul] at he
    exact he.symm
  odd g hg x := by
    have he := Central.Parameters.twisted q a g x
    rw [show Central.det S g = -1 from hg,neg_one_smul] at he
    simpa using congrArg Neg.neg he.symm
  switch := ⟨t,ho⟩

/-- The differentiated action on a map *into* the full representation,
only assuming it intertwines the special group. -/
theorem derivative (q : v.Regular y) {X : Action (SpecialGroup S)}
    (d : Differential S (SpecialGroup S).subtype X)
    (line : ∀ i x y, S.dirs.curve i (x+y) = S.dirs.curve i x * S.dirs.curve i y)
    (f : X.V →L[ℂ] (T.rep s z y).V)
    (hf : ∀ g : SpecialGroup S, ∀ x, f (X.act g x) = v.action y g.val (f x)) (r : S.R) x :
    f (d.d r x) = q.d r (f x) := by
  have := q.poly
  have : SeparatingDual ℂ (T.rep s z y).V := Analysis.SectionTen.Moment.separating
  have hc (i : S.dirs.generators) (u : ℝ) : S.det (S.dirs.curve i u) = 1 := by
    rw [← add_halves u,line,Orthogonal.mul,FinalTwist.square]
  let dirs : Directions (SpecialGroup S) S.R :=
    ⟨S.dirs.generators,fun i u ↦ ⟨_,hc i u⟩,S.dirs.span⟩
  let R : SpecialGroup S →* (X.V →L[ℂ] X.V) :=
    { toFun := fun g ↦ ⟨X.act g,X.cont g⟩
      map_one' := by ext a; change X.act 1 a = a; rw [map_one] <;> rfl
      map_mul' := by intro g k; ext a; change X.act (g*k) a = _; rw [map_mul] <;> rfl }
  have hX : Compatible dirs R d.d := fun i ↦ d.compat i (dirs.curve i) (fun _ ↦ rfl)
  have hY : Compatible dirs ((v.action y).comp (SpecialGroup S).subtype) q.d := q.derived
  exact hX.intertwine hY f hf r x

theorem positive_embed (q : v.Regular y) (c : PfaffianBlock F (SpecialGroup S).subtype b)
    (hn : F.χ F.F.w ≠ 0)
    (line : ∀ i x y, S.dirs.curve i (x+y) = S.dirs.curve i x * S.dirs.curve i y)
    (i : I) (f : (b.π i).V →L[ℂ] (T.rep s z y).V)
    (hf : ∀ g : SpecialGroup S, ∀ x, f ((b.π i).act g x) = v.action y g.val (f x)) x :
    F.involution q (f x) = f x := by
  change (F.χ F.F.w)⁻¹ • q.d F.F.w.val (f x) = _
  rw [← derivative q (c.d i) line f hf,c.eval,map_smul,inv_smul_smul₀ hn]

/-- No label of the chosen infinitesimal block can occur on the
opposite eigenspace, irrespective of whether the positive one is listed. -/
theorem excludes (q : v.Regular y) (c : PfaffianBlock F (SpecialGroup S).subtype b)
    (a : F.Action) (ho : S.det t = -1) (hj : Function.Involutive (F.involution q))
    (hn : F.χ F.F.w ≠ 0)
    (line : ∀ i x y, S.dirs.curve i (x+y) = S.dirs.curve i x * S.dirs.curve i y)
    (hy : T.Irr s z y) (i : I) :
    ¬ Nonempty (Action.Match (b.π i) (pull (outer t) (pfaffian q a ho hj).positive)) := by
  rintro ⟨m⟩
  let p := pfaffian q a ho hj
  let l := (p.piece hy).next (outer_apply t)
  let f := l.embed.comp m.f
  have hf (g : SpecialGroup S) (x) : f ((b.π i).act g x) = v.action y g.val (f x) := by
    exact (congrArg l.embed (m.intertwines g x)).trans (l.embedding _ _)
  have := (b.simple i).1
  obtain ⟨x,hx⟩ := exists_ne (0 : (b.π i).V)
  have he : p.proj (f x) = f x := p.proj_eq ((p.fixed _).mpr (positive_embed q c hn line i f hf x))
  have hzero : p.proj (f x) = 0 := by
    change p.proj (v.action y t⁻¹ (m.f x).val) = _
    rw [p.proj_odd ((Orthogonal.inv t).trans ho),p.proj_eq (m.f x).prop,sub_self,map_zero]
  have hleft : Function.LeftInverse l.project l.embed := l.left
  exact hx ((hleft.injective.comp m.top.injective) ((he.symm.trans hzero).trans (map_zero f).symm))

variable [hCharacterIndependent : Fact (LocalData.CharacterIndependentOn D)]
  [hCharacterAdditive : Fact (LocalData.CharacterAdditiveOn D)]

/-- A full class may initially miss the whole block. Only the positive
eigenspace can contribute to the projected distribution. -/
theorem project_positive (q : v.Regular y) (c : PfaffianBlock F (SpecialGroup S).subtype b)
    (a : F.Action) (ho : S.det t = -1) (hj : Function.Involutive (F.involution q))
    (hn : F.χ F.F.w ≠ 0)
    (line : ∀ i x y, S.dirs.curve i (x+y) = S.dirs.curve i x * S.dirs.curve i y)
    (hy : T.Irr s z y) (hx : A ∈ D.characters _) (hc : A.ClosedUnderSubobjects)
    (hm : pull (specialMap v) (T.rep s z y) ∈ A.cw) :
    let Y := (pfaffian q a ho hj).positive
    Y ∈ A.cw ∧ projector b hx hc (A.trace (pull (specialMap v) (T.rep s z y))) =
      projector b hx hc (A.trace Y) := by
  let p := pfaffian q a ho hj
  let l := p.piece hy
  let r := l.next (outer_apply t)
  obtain ⟨e⟩ := quotient_pair l r (p.sum hy ho)
  obtain ⟨e'⟩ := quotient_pair r l (fun x ↦ (add_comm _ _).trans (p.sum hy ho x))
  refine ⟨hc e' hm,?_⟩
  rw [(hCharacterAdditive.out _ hx).2 _ (hc e hm) _ hm _ (hc e' hm) e,map_add,
    projector_zero hx hc b (hc e hm) (simplePull (outer t) (outer_onto _) (p.simple hy))
      (excludes q c a ho hj hn line hy),zero_add]

end BMSZ.Theory.FinePaper
