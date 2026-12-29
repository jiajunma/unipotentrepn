import CombUnipotent.Symmetric.MarkedLinearCross

/-! # Pulling the imaginary character back from the linear normalizer quotient -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.LinearParameter
open Module Standard MulAction _root_.BMSZ.Counting.Symmetric.Marked.Frame

variable {n : ℕ} {q : Bool} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {X : LinearData q W} {κ : Prop} {w : Fin n → ℤ} (P : LinearParameter X κ w)

theorem unnumber : P.marking = P.family.1⁻¹ • P.tag :=
  (inv_smul_smul P.family.1 P.marking).symm

def realMap : P.tag.stab →* RealWeyl P.triple.H :=
  P.frame.linear_weyl.symm.toMonoidHom.comp
    ((Subgroup.inclusion P.marking.stab_le).comp
      (stabilizerEquivStabilizer P.unnumber).toMonoidHom)

theorem realMap_injective : Function.Injective P.realMap :=
  P.frame.linear_weyl.symm.injective.comp ((Subgroup.inclusion_injective P.marking.stab_le).comp
    (stabilizerEquivStabilizer P.unnumber).injective)

theorem realMap_image (k : P.tag.stab) :
    P.frame.linear_weyl (P.realMap k) =
      Subgroup.inclusion P.marking.stab_le (stabilizerEquivStabilizer P.unnumber k) :=
  P.frame.linear_weyl.apply_symm_apply _

theorem realMap_val (k : P.tag.stab) :
    (P.frame.linear_weyl (P.realMap k)).val = P.family.1⁻¹ * k.val * P.family.1 := by
  rw [P.realMap_image]
  change (stabilizerEquivStabilizer P.unnumber k).val = _
  rw [stabilizerEquivStabilizer_apply, MulAut.conj_apply, inv_inv]

theorem realMap_carries (k : P.tag.stab) (g : Subgroup.normalizer (P.triple.H : Set X.group))
    (hg : QuotientGroup.mk g = P.realMap k) :
    Carries P.B P.B (P.family.1⁻¹ * k.val * P.family.1) g.val.val := by
  rw [← P.realMap_val, ← hg]
  exact P.frame.linear_weyl_apply g

theorem sign (k : P.tag.stab) :
    (P.x.imaginaryCharacter false (P.frame.linear_weyl (P.realMap k)) : ℂ) =
      P.tag.imSign false k := by
  rw [P.realMap_image]
  exact P.tag.pullback_character false P.unnumber k

end BMSZ.Counting.Symmetric.Marked.LinearParameter
