import CombUnipotent.Theory.FiniteTypeSchur

/-! # The sum of the two conjugate projections on a full irreducible -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open FinalTwist
open Langlands (pull)
open UnitaryLift (ShortExact)

namespace Orthogonal
variable {S : Stage} {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    {u : Position C S s z} {a : T.A} {Y : Action (SpecialGroup S)}
    {t : S.G} {σ : SpecialGroup S →* SpecialGroup S}

namespace Piece
variable (p : Piece u a Y)

def P : Map T s z a a := p.embed.comp p.project

theorem fixed (x) : p.P (p.P x) = p.P x := by
  change p.embed (p.project (p.embed (p.project x))) = _
  rw [p.left]
  rfl

theorem stable : Even u p.P := by
  intro g hg x
  let y : SpecialGroup S := ⟨g,hg⟩
  change p.embed (p.project (u.action a y.val x)) = _
  rw [p.projection,p.embedding]
  rfl

theorem fixed_other (t : S.G) (x) :
    other u t p.P (other u t p.P x) = other u t p.P x := by
  rw [other_apply,other_apply,← act_mul,inv_mul_cancel,act_one,p.fixed]

theorem z_scalar (h : S.det t = -1) (ha : T.Irr s z a)
    (k : (T.rep s z a).FiniteType) :
    ∃ c : ℂ, ∀ x, p.P x + other u t p.P x = c • x := by
  have hA : (T.rep s z a).Intertwines (T.rep s z a) (p.P + other u t p.P) := by
    intro g
    obtain ⟨g,rfl⟩ := u.group.surjective g
    exact p.stable.average h g
  exact k.scalar hA ha.2

theorem complement (h : S.det t = -1) (ha : T.Irr s z a)
    (k : (T.rep s z a).FiniteType) (proper : ¬ ∀ x, p.P x = x) (x) :
    p.P x + other u t p.P x = x := by
  obtain ⟨c,hc⟩ := p.z_scalar h ha k
  have hn : c ≠ 0 := by
    intro e
    have hq (y) : other u t p.P y = -p.P y := by
      have he := hc y
      rw [e,zero_smul] at he
      exact eq_neg_of_add_eq_zero_right he
    let := p.nonzero
    obtain ⟨v,hv⟩ := exists_ne (0 : Y.V)
    have he := p.fixed_other t (p.embed v)
    rw [hq,hq,map_neg,p.fixed,neg_neg] at he
    have hx : p.P (p.embed v) = p.embed v := congrArg p.embed (p.left v)
    rw [hx] at he
    have hz : (2 : ℂ) • p.embed v = 0 := by
      rw [two_smul,← neg_eq_iff_add_eq_zero]
      exact he.symm
    have he0 := (smul_eq_zero.mp hz).resolve_left (by norm_num)
    exact hv (by rw [← p.left v,he0,map_zero])
  push Not at proper
  obtain ⟨v,hv⟩ := proper
  let w := p.P v - v
  have hw : w ≠ 0 := sub_ne_zero.mpr hv
  have hz : p.P w = 0 := by unfold w;rw [map_sub,p.fixed,sub_self]
  have he := hc w
  rw [hz,zero_add] at he
  have hd := p.fixed_other t w
  rw [he,map_smul,he,← mul_smul] at hd
  have hu : c*c = c := smul_left_injective ℂ hw hd
  have h1 : c = 1 := mul_left_cancel₀ hn (hu.trans (mul_one c).symm)
  rw [hc,h1,one_smul]

end Piece
end Orthogonal

end BMSZ.Theory
