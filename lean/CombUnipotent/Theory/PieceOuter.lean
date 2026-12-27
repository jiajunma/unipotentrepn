import CombUnipotent.Theory.PieceTotal

/-! # The odd component acting on the special subgroup and on its summands -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open FinalTwist
namespace Orthogonal
variable {S : Stage}

def outer (t : S.G) : SpecialGroup S →* SpecialGroup S :=
  ((MulAut.conj t).toMonoidHom.comp (SpecialGroup S).subtype).codRestrict (SpecialGroup S)
    (fun g ↦ by
      change S.det (t * g.val * t⁻¹) = 1
      rw [mul,mul,show S.det g.val = 1 from g.property,inv,mul_one,FinalTwist.square])

theorem outer_apply (t : S.G) (x : SpecialGroup S) :
    (outer t x).val = t * x.val * t⁻¹ := rfl

theorem outer_onto (t : S.G) : Function.Surjective (outer t) := by
  intro x
  refine ⟨outer t⁻¹ x,Subtype.ext ?_⟩
  rw [outer_apply,outer_apply,inv_inv,mul_assoc t⁻¹,mul_inv_cancel_left,mul_inv_cancel_right]

theorem outer_position {T : Tower} {C : Charts T} {s : Kind} {z : Signs}
    (w : Position C S s z) (t : S.G) (x : SpecialGroup S) :
    specialMap w (outer t x) = w.group t * specialMap w x * (w.group t)⁻¹ := by
  change w.group (t * x.val * t⁻¹) = w.group t * w.group x.val * (w.group t)⁻¹
  rw [map_mul,map_mul,map_inv]

end Orthogonal

end BMSZ.Theory
