import CombUnipotent.Theory.PieceConjugate
import CombUnipotent.Theory.ActionMatch

/-! # The two actual summands exhaust restriction when the special class moves -/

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
  (moved : ¬ Nonempty (Action.Match Y (pull σ Y)))

include h moved in
theorem proper : ¬ ∀ x, p.P x = x := by
  intro total
  have he (x) : (p.next h).P x = x := by
    rw [p.next_P,other_apply,total,← act_mul,mul_inv_cancel,act_one]
  exact moved ⟨(p.whole total).symm.trans ((p.next h).whole he)⟩

include odd ha k moved

theorem exhaust (x) : p.P x + (p.next h).P x = x := by
  rw [p.next_P]
  exact p.complement ((inv t).trans odd) ha k (p.proper h moved) x

theorem kernel : LinearMap.ker p.project.toLinearMap =
    LinearMap.range (p.next h).embed.toLinearMap := by
  let q := p.next h
  have he (x) : p.P x + q.P x = x := p.exhaust h odd ha k moved x
  ext x
  change p.project x = 0 ↔ ∃ y, q.embed y = x
  constructor
  · intro hx
    refine ⟨q.project x,?_⟩
    have e := he x
    change p.embed (p.project x) + q.P x = x at e
    rw [hx,map_zero,zero_add] at e
    exact e
  · rintro ⟨y,rfl⟩
    have e := he (q.embed y)
    rw [show q.P (q.embed y) = q.embed y from congrArg q.embed (q.left y),
      add_eq_right] at e
    exact (p.left _).symm.trans ((congrArg p.project e).trans (map_zero _))

include h in
theorem split (p : Piece u a Y) :
    Nonempty (ShortExact (pull σ Y) (pull (specialMap u) (T.rep s z a)) Y) := by
  let q := p.next h
  have hl : Function.LeftInverse q.project q.embed := q.left
  exact ⟨q.embed,p.project,q.embedding,p.projection,
    hl.isClosedEmbedding q.project.continuous q.embed.continuous,
    p.openProjection,fun y ↦ ⟨p.embed y,p.left y⟩,p.kernel h odd ha k moved⟩

end Piece
end Orthogonal

end BMSZ.Theory
