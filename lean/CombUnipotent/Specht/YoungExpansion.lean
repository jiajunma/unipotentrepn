import CombUnipotent.Specht.BiSimple

/-! # The regular character of the symmetric group in the Specht basis -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm OAI.Saxl
variable {n : ℕ}

theorem young_expansion (f : classFunctions n) (g : Perm (Fin n)) :
    (∑ p : Nat.Partition n, charFunctional (spechtCharacter p).val f.val *
      (young p).character g) = f.val g := by
  have h : f ∈ Submodule.span ℂ (Set.range (spechtCharacter (n := n))) := by
    rw [spechtCharacter_span]; trivial
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨p,rfl⟩ := h
    simp_rw [spechtCharacter_orthonormal,ite_mul,one_mul,zero_mul]
    rw [sum_ite_eq,ite_eq_left (mem_univ _)]
    rfl
  | zero => simp
  | add f h _ _ ih jh =>
    simp only [Submodule.coe_add,map_add,add_mul,sum_add_distrib,ih,jh,Pi.add_apply]
  | smul c f _ ih =>
    simp only [Submodule.coe_smul,map_smul,smul_eq_mul,mul_assoc,← mul_sum,ih,Pi.smul_apply]

def regular (n : ℕ) : classFunctions n := by
  refine ⟨fun g ↦ if g = 1 then (Nat.card (Perm (Fin n)) : ℂ) else 0,?_⟩
  intro g h he
  obtain ⟨k,rfl⟩ := isConj_iff.mp (isConj_of_permPartition_eq he)
  simp

theorem regular_coord (p : Nat.Partition n) :
    charFunctional (spechtCharacter p).val (regular n).val = (young p).character 1 := by
  change (Nat.card (Perm (Fin n)) : ℂ)⁻¹ *
    (∑ g : Perm (Fin n), (if g = 1 then (Nat.card (Perm (Fin n)) : ℂ) else 0) *
      (young p).character g⁻¹) = _
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true,inv_one]
  rw [inv_mul_cancel_left₀ (complex_card_ne_zero _)]

theorem regular_sum (g : Perm (Fin n)) :
    (∑ p : Nat.Partition n, (young p).character 1 * (young p).character g) =
      if g = 1 then (Nat.card (Perm (Fin n)) : ℂ) else 0 := by
  simp_rw [← regular_coord]
  exact young_expansion (regular n) g

theorem card_blocks {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (e : I ⊕ J ≃ K) :
    Nat.card (Colors K (Fintype.card J)) * (Nat.card (Perm I) * Nat.card (Perm J)) =
    Nat.card (Perm K) := by
  have hc : Nat.card (K → Bool) = Nat.card (I → Bool) * Nat.card (J → Bool) := by
    simp only [Nat.card_eq_fintype_card,Fintype.card_fun,← Fintype.card_congr e,
      Fintype.card_sum,pow_add]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := K → Bool))
  rw [← card_signed,orbit_card e,Nat.card_prod,card_signed,card_signed,hc]
  ac_rfl

end BMSZ.Counting.Wreath
