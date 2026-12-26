import CombUnipotent.Specht.ExtraTerm

/-! # Signed averaging and the size obstruction on the negative block -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Roots Sum OAI.Saxl
variable {a b z n : ℕ} {K : Type} [Fintype K] (e : Fin a ⊕ Fin b ≃ K)
  (d : Fin b ⊕ Fin z ≃ Fin n) (col : Bool) (p : Nat.Partition a) (q : Nat.Partition n)
  (g : SignedPerm K)

theorem factor_neg (y : SignedPerm (Fin z)) :
    factor col true y = ordinary col y.π * parity y := rfl

theorem factor_pos (y : SignedPerm (Fin z)) :
    factor col false y = ordinary col y.π := mul_one _

theorem factor_inv (side : Bool) (y : SignedPerm (Fin z)) :
    factor col side y⁻¹ = factor col side y := by
  cases side
  · rw [factor_pos,factor_pos,inv_perm,ordinary_inv]
  · rw [factor_neg,factor_neg,inv_perm,ordinary_inv,parity_inv]

def extraMean {I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V] [Module ℂ V]
    (f : I ⊕ J ≃ K ⊕ Fin z) (ρ : Representation ℂ (Perm I × Perm J) V)
    (m : Colors (K ⊕ Fin z) (Fintype.card J)) :=
  mean fun y ↦ atColor f ρ m (blocks (g,y)) * factor col true y

theorem extra_cancel {I J V : Type} [Fintype I] [Fintype J] [AddCommGroup V] [Module ℂ V]
    (f : I ⊕ J ≃ K ⊕ Fin z) (ρ : Representation ℂ (Perm I × Perm J) V)
    (m : Colors (K ⊕ Fin z) (Fintype.card J)) (h : ¬∀ i, m.val (inr i) = true) :
    extraMean col g f ρ m = 0 := by
  obtain ⟨i,hi⟩ := not_forall.mp h
  apply mean_cancel _ (SignedPerm.flip i)
  intro y
  have he : blocks (g,y*SignedPerm.flip i) = blocks (g,y) * SignedPerm.flip (inr i) := by
    rw [← right_flip]
    change _ = _ * blocks (1,SignedPerm.flip i)
    rw [← map_mul]
    simp [Prod.mk_mul_mk]
  have hf : factor col true (SignedPerm.flip i) = -1 := by
    rw [factor_neg,show (SignedPerm.flip i).π = 1 from rfl,map_one,one_mul,parity_flip]
  rw [he,at_sign _ _ _ _ _ rfl,phase_flip,ite_eq_right hi,map_mul,hf]
  ring

theorem extra_short (f : Fin a ⊕ Fin n ≃ K ⊕ Fin z) (h : n < z) :
    mean (fun y ↦ (label f p q).character (blocks (g,y)) * factor col true y) = 0 := by
  simp only [label,bi_character,sum_mul,mean_sum]
  apply sum_eq_zero
  intro m _
  apply extra_cancel
  intro he
  have hh := congrArg weight ((fill_iff m.val).mpr he)
  rw [weight_fill,m.prop] at hh
  have := Fintype.card_fin n
  have := Fintype.card_fin z
  omega

theorem extra_survive :
    mean (fun y ↦ (label (extra e d) p q).character (blocks (g,y)) * factor col true y) =
      ∑ m : Colors K (Fintype.card (Fin b)),
        extraMean col g (extra e d) (pairYoung p q) (extendColor d m) := by
  simp only [label,bi_character,sum_mul,mean_sum]
  symm
  let : DecidableEq (K ⊕ Fin z) := Classical.typeDecidableEq _
  refine Fintype.sum_of_injective (extendColor d) (extend_inj _) _ _ ?_ (fun _ ↦ rfl)
  intro m hm
  exact extra_cancel col g (extra e d) (pairYoung p q) m (mt (extend_range d m).mpr hm)

end BMSZ.Counting.Wreath
