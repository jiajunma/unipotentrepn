import CombUnipotent.Theory.PieceScalar

/-! # Translate an actual direct summand of a restriction -/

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

theorem openProjection : IsOpenMap p.project := by
  apply IsOpenMap.of_sections
  intro y
  refine ⟨fun v ↦ y + p.embed (v - p.project y),
    (continuous_const.add (p.embed.continuous.comp (continuous_id.sub continuous_const))).continuousAt,
    by simp,fun a ↦ ?_⟩
  rw [map_add,p.left,add_sub_cancel]

def whole (h : ∀ x, p.P x = x) :
    Action.Match (pull (specialMap u) (T.rep s z a)) Y := by
  have hl : Function.LeftInverse p.embed p.project := h
  exact ⟨p.project,p.projection,
    Topology.IsEmbedding.of_leftInverse hl p.embed.continuous p.project.continuous,
    fun v ↦ ⟨p.embed v,p.left v⟩⟩

variable (h : ∀ x, (σ x).val = t * x.val * t⁻¹)

def next (h : ∀ x, (σ x).val = t * x.val * t⁻¹) : Piece u a (pull σ Y) where
  nonzero := p.nonzero
  embed := (u.action a t⁻¹).comp p.embed
  project := p.project.comp (u.action a t)
  left x := by
    change Y.V at x
    change p.project (u.action a t (u.action a t⁻¹ (p.embed x))) = x
    rw [← act_mul,mul_inv_cancel,act_one,p.left]
  embedding g x := by
    change Y.V at x
    change u.action a t⁻¹ (p.embed (Y.act (σ g) x)) = u.action a g.val (u.action a t⁻¹ (p.embed x))
    rw [p.embedding,h,← act_mul,← act_mul,← mul_assoc,inv_mul_cancel_left]
  projection g x := by
    change p.project (u.action a t (u.action a g.val x)) = Y.act (σ g) (p.project (u.action a t x))
    rw [← p.projection,h,← act_mul,← act_mul,inv_mul_cancel_right]

theorem next_P (x) : (p.next h).P x = other u t⁻¹ p.P x := by
  rw [other_apply,inv_inv]
  rfl

end Piece
end Orthogonal

end BMSZ.Theory
