import CombUnipotent.Specht.ColorRegular

/-! # The complete regular character identity for the signed permutation group -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm
variable {K : Type} [Fintype K] {a b n : ℕ}
  (e : Fin a ⊕ Fin b ≃ K) (p : Nat.Partition a) (q : Nat.Partition b)

abbrev label := bi e (pairYoung p q)

theorem label_simple : (label e p q).IsIrreducible := young_simple _ _ _

theorem label_one :
    (label e p q).character 1 =
    (Nat.card (Colors K (Fintype.card (Fin b))) : ℂ) *
      ((young p).character 1 * (young q).character 1) := by
  rw [label,bi_character]
  simp only [at_identity,sum_const,card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]

theorem sum_at_weight [DecidableEq K] (g : SignedPerm K) :
    (∑ p : Nat.Partition a, ∑ q : Nat.Partition b,
      (label e p q).character 1 * (label e p q).character g) =
    if g.π = 1 then (Nat.card (Perm K) : ℂ) *
      ∑ m : Colors K (Fintype.card (Fin b)), phase m.val g else 0 := by
  simp_rw [label_one]
  have hx p q : (label e p q).character g = ∑ m, atColor e (pairYoung p q) m g :=
    character_cosets _ _ (fun m ↦ permute (move e m)) (signedOrbit e) (fun _ _ ↦ rfl) g
  simp only [hx,mul_sum,mul_assoc]
  have hs {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (f : A → B → C → ℂ) :
      (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ i, ∑ j, f i j k := by
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
  rw [hs]
  simp only [← mul_sum]
  have hm (m : Colors K (Fintype.card (Fin b))) := sum_color e m g
  simp only [mul_assoc,← mul_sum] at hm
  simp_rw [hm]
  split
  · simp only [← mul_sum]
    rw [← card_blocks e,Nat.cast_mul,Nat.cast_mul]
    ring
  · simp

theorem signed_regular (g : SignedPerm (Fin n)) :
    (∑ r : Fin (n+1), ∑ p : Nat.Partition (n-r.val), ∑ q : Nat.Partition r.val,
      (label (cuts r) p q).character 1 * (label (cuts r) p q).character g) =
    if g = 1 then (Nat.card (SignedPerm (Fin n)) : ℂ) else 0 := by
  simp_rw [sum_at_weight]
  by_cases he : g.π = 1
  · simp only [he,ite_true,← mul_sum]
    have hh (r : Fin (n+1)) :
        (∑ m : Colors (Fin n) (Fintype.card (Fin r.val)),phase m.val g) =
        ∑ m : {m : Fin n → Bool // cutSize m = r},phase m.val g := by
      symm
      refine Fintype.sum_equiv (fiberColors r) _ _ ?_
      intro m; rfl
    simp_rw [hh]
    rw [Fintype.sum_fiberwise cutSize (fun m ↦ phase m g),phase_total,he,
      card_signed,Nat.cast_mul]
    have h1 : permute (1 : Perm (Fin n)) = 1 := map_one _
    rw [h1,mul_ite,mul_zero]
  · have hn : g ≠ 1 := fun e ↦ he (congrArg SignedPerm.π e)
    simp [he,hn]

end BMSZ.Counting.Wreath
