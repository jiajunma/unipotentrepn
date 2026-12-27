import CombUnipotent.Theory.PieceSplit

/-! # A summand is the entire restriction if it is equivalent to its conjugate -/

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


variable (h : ∀ x, (σ x).val = t * x.val * t⁻¹)
  (odd : S.det t = -1) (ha : T.Irr s z a) (k : (T.rep s z a).FiniteType)

theorem zero_second (e : ∀ x, p.P x + (p.next h).P x = x) (v : Y.V) :
    p.project ((p.next h).embed v) = 0 := by
  let q := p.next h
  have u : p.P (q.embed v) + q.P (q.embed v) = q.embed v := e _
  rw [show q.P (q.embed v) = q.embed v from congrArg q.embed (q.left v),add_eq_right] at u
  exact (p.left _).symm.trans ((congrArg p.project u).trans (map_zero _))

def cross (m : Action.Match Y (pull σ Y)) : Map T s z a a :=
  (p.next h).embed.comp (m.f.comp p.project)

theorem cross_even (m : Action.Match Y (pull σ Y)) : Even u (p.cross h m) := by
  intro g hg x
  let y : SpecialGroup S := ⟨g,hg⟩
  change (p.next h).embed (m.f (p.project (u.action a y.val x))) =
    u.action a y.val ((p.next h).embed (m.f (p.project x)))
  rw [p.projection,m.intertwines y,(p.next h).embedding]

include h odd ha k
theorem total (m : Action.Match Y (pull σ Y)) : ∀ x, p.P x = x := by
  by_contra hne
  have sum (x) : p.P x + (p.next h).P x = x := by
    rw [p.next_P]
    exact p.complement ((inv t).trans odd) ha k hne x
  let F := p.cross h m
  have hf : (T.rep s z a).Intertwines (T.rep s z a) (F + other u t F) := by
    intro g
    obtain ⟨r,rfl⟩ := u.group.surjective g
    exact (p.cross_even h m).average odd r
  obtain ⟨c,he⟩ := k.scalar hf ha.2
  let := p.nonzero
  obtain ⟨v,hv⟩ := exists_ne (0 : Y.V)
  have hn := he (p.embed v)
  have ho : other u t F (p.embed v) = 0 := by
    change u.action a t ((p.next h).embed (m.f (p.project ((p.next h).embed v)))) = 0
    rw [p.zero_second h sum,map_zero,map_zero,map_zero]
  change F (p.embed v) + other u t F (p.embed v) = _ at hn
  rw [ho,add_zero] at hn
  change (p.next h).embed (m.f (p.project (p.embed v))) = _ at hn
  rw [p.left] at hn
  have he0 := congrArg p.project hn
  rw [p.zero_second h sum (m.f v),map_smul,p.left] at he0
  rw [(smul_eq_zero.mp he0.symm).resolve_right hv,zero_smul] at hn
  apply hv
  apply m.top.injective
  rw [map_zero]
  exact ((p.next h).left _).symm.trans ((congrArg (p.next h).project hn).trans (map_zero _))

end Piece
end Orthogonal

end BMSZ.Theory
