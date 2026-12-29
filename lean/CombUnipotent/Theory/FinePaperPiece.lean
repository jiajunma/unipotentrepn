import CombUnipotent.Theory.PieceOuter

/-! # A simple summand of the restriction from an odd involution -/

noncomputable section

namespace BMSZ.Theory.FinePaper
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical
open Construction Analysis.SectionTen.InductionStep
open Counting.Continuation CharacterSpace Langlands Orthogonal

variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {v : Position C S s z} {y : T.A} {t : S.G}

/-- The normalised Pfaffian supplies this operator. -/
structure Skew (v : Position C S s z) (y : T.A) where
  J : Map T s z y y
  twice : Function.Involutive J
  even : Orthogonal.Even v J
  odd : Orthogonal.Odd v J
  switch : ∃ t : S.G, S.det t = -1

namespace Skew

variable (p : Skew v y)

abbrev plus : Submodule ℂ (T.rep s z y).V :=
  (p.J - ContinuousLinearMap.id ℂ _).ker

theorem fixed (x : (T.rep s z y).V) : x ∈ p.plus ↔ p.J x = x :=
  sub_eq_zero

def proj : Map T s z y y :=
  (2 : ℂ)⁻¹ • (p.J + ContinuousLinearMap.id ℂ _)

theorem apply_proj (x) : p.proj x = (2 : ℂ)⁻¹ • (p.J x + x) := rfl

theorem proj_in (x) : p.proj x ∈ p.plus := by
  rw [p.fixed,p.apply_proj,map_smul,map_add,p.twice,add_comm]

theorem proj_eq {x} (hx : x ∈ p.plus) : p.proj x = x := by
  rw [p.apply_proj,(p.fixed x).mp hx,← two_smul ℂ,inv_smul_smul₀ (by norm_num)]

theorem proj_even : Orthogonal.Even v p.proj := by
  intro g hg x
  rw [p.apply_proj,p.even g hg,p.apply_proj,map_smul,map_add]

theorem proj_odd (ho : S.det t = -1) (x) :
    p.proj (v.action y t x) = v.action y t (x - p.proj x) := by
  rw [p.apply_proj,p.odd t ho,p.apply_proj,map_sub,map_smul,map_add]
  apply smul_right_injective _ (show (2 : ℂ) ≠ 0 by norm_num)
  dsimp only
  rw [smul_inv_smul₀ (show (2:ℂ) ≠ 0 by norm_num),smul_sub,
    smul_inv_smul₀ (show (2:ℂ) ≠ 0 by norm_num),two_smul]
  abel

theorem nonzero (hy : T.Irr s z y) : Nontrivial p.plus := by
  have := hy.2.1
  obtain ⟨x,hx⟩ := exists_ne (0 : (T.rep s z y).V)
  obtain ⟨t,ho⟩ := p.switch
  have aux : ∃ w, p.proj w ≠ 0 := by
    by_contra! hn
    have h := hn (v.action y t x)
    rw [p.proj_odd ho,hn,sub_zero] at h
    apply hx
    rw [← act_one v y x,← inv_mul_cancel t,act_mul,h,map_zero]
  obtain ⟨w,hw⟩ := aux
  exact ⟨⟨⟨_,p.proj_in w⟩,0,fun e ↦ hw (congrArg Subtype.val e)⟩⟩

theorem stable (g : SpecialGroup S) :
    p.plus ≤ p.plus.comap ((T.rep s z y).act (specialMap v g)) := by
  intro x hx
  change v.action y g.val x ∈ p.plus
  rw [p.fixed,p.even _ g.property,(p.fixed x).mp hx]

def positive : Action (SpecialGroup S) where
  V := p.plus
  act := Representation.subrepresentation ((T.rep s z y).act.comp (specialMap v)) p.plus p.stable
  cont g := (((T.rep s z y).cont (specialMap v g)).comp continuous_subtypeVal).subtype_mk _

def piece (hy : T.Irr s z y) : Piece v y p.positive where
  nonzero := p.nonzero hy
  embed := p.plus.subtypeL
  project := p.proj.codRestrict p.plus p.proj_in
  left x := Subtype.ext (p.proj_eq (show x.val ∈ p.plus from x.prop))
  embedding _ _ := rfl
  projection g x := Subtype.ext (p.proj_even _ g.property x)

/-- All translates are tested to avoid using an algebraic sum of
closed subspaces as a closed subrepresentation. -/
theorem simple (hy : T.Irr s z y) : p.positive.Simple := by
  let l := p.piece hy
  refine ⟨l.nonzero,fun W hW hw ↦ ?_⟩
  let d (g : S.G) := l.project.comp (v.action y g)
  let U := ⨅ g : S.G, W.comap (d g).toLinearMap
  have mem (x) : x ∈ U ↔ ∀ g, l.project (v.action y g x) ∈ W :=
    Submodule.mem_iInf _
  have hc : IsClosed (U : Set (T.rep s z y).V) := by
    rw [show (U : Set (T.rep s z y).V) = ⋂ g : S.G, (d g) ⁻¹' (W : Set p.positive.V) from
      Set.ext fun x ↦ by rw [Set.mem_iInter]; exact mem x]
    exact isClosed_iInter fun g ↦ hW.preimage (d g).continuous
  have hs (k : S.G) (x) (hx : x ∈ U) : v.action y k x ∈ U := by
    apply (mem _).mpr
    intro g
    rw [← act_mul]
    exact (mem _).mp hx _
  rcases Position.simple (u := v) hy U hc hs with h|h
  · left
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have he : l.embed x ∈ U := by
      refine (mem _).mpr fun g ↦ ?_
      rcases Orthogonal.sign g with hg|hg
      · let k : SpecialGroup S := ⟨g,hg⟩
        change l.project (v.action y k.val (l.embed x)) ∈ W
        rw [l.projection,l.left]
        exact hw _ _ hx
      · have hz : l.project (v.action y g (l.embed x)) = 0 := by
          apply Subtype.ext
          change p.proj (v.action y g x.val) = 0
          rw [p.proj_odd hg,p.proj_eq x.prop,sub_self,map_zero]
        rw [hz]
        exact W.zero_mem
    rw [h,Submodule.mem_bot] at he
    rw [Submodule.mem_bot,← l.left x,he,map_zero]
  · right
    apply top_unique
    intro x _
    have hx := (mem _).mp (show l.embed x ∈ U by rw [h]; trivial) 1
    rwa [act_one,l.left] at hx

end Skew
end BMSZ.Theory.FinePaper
