import CombUnipotent.Specht.OddTrace

/-! # The one-label and two-label inductions underlying Counting Lemma 8.4 -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired OAI.Saxl
variable {K : Type} [Fintype K] {n a b : ℕ}

theorem diagonal_odd (e : Fin n ⊕ Fin n ≃ K) (p : Nat.Partition n)
    (g : SignedPerm K) (h : parity g ≠ 1) : (label e p p).character g = 0 := by
  have he := swapped_trace e e p p g
  by_contra hn
  exact h (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))

theorem coind_standard [Nonempty K] (e : Fin a ⊕ Fin b ≃ K)
    (f : Fin b ⊕ Fin a ≃ K) (p : Nat.Partition a) (q : Nat.Partition b) (g : SignedPerm K) :
    character (V := coindV (even K).subtype (evenLabel e p q))
      (coind (even K).subtype (evenLabel e p q)) g =
      (label e p q).character g + (label f q p).character g := by
  obtain ⟨c,hc⟩ := (signed_cut K).odd
  rw [swapped_trace e]
  rcases mul_self_eq_one_iff.mp (parity_sq g) with h|h
  · let x : even K := ⟨g,h⟩
    rw [h,one_mul]
    refine ((odd_double hc).restricted (evenLabel e p q) x (carry c x) (carry_mul _ _)).trans ?_
    exact congrArg ((label e p q).character g + ·) (carry_trace (label e p q) c x)
  · rw [(odd_double hc).vanishes _ g (by rw [h]; norm_num),h,neg_one_mul,add_neg_cancel]

theorem coind_diagonal [Nonempty (Fin n)] (e : Fin n ⊕ Fin n ≃ Doubled (Fin n))
    (p : Nat.Partition n) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    (coind (even _).subtype (piece (youngMetric p) s)).character =
    (label e p p).character := by
  obtain ⟨a,ha⟩ := (signed_cut (Doubled (Fin n))).odd
  funext g
  by_cases h : parity g = 1
  · let x : even (Doubled (Fin n)) := ⟨g,h⟩
    rw [frame_character]
    exact ((odd_double ha).restricted _ x (carry a x) (carry_mul _ _)).trans
      (switched_sum _ ha x s hs)
  · rw [(odd_double ha).vanishes _ _ h,diagonal_odd e p g h]

theorem coind_empty [IsEmpty K] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (even K) V) (g : SignedPerm K) :
    (coind (even K).subtype ρ).character g = ρ.character ⟨g,by rw [even_empty]; trivial⟩ := by
  have ht (x : SignedPerm K) : x ∈ even K := by rw [even_empty]; trivial
  let d : Unit × even K ≃ SignedPerm K :=
    ⟨fun x ↦ x.2.val,fun x ↦ ((),⟨x,ht x⟩),fun _ ↦ rfl,fun _ ↦ rfl⟩
  rw [character_cosets _ _ (fun _ ↦ 1) d (fun _ _ ↦ (one_mul _).symm),Fintype.sum_unique,
    term_eval _ _ (show Function.Injective (even K).subtype from Subtype.val_injective)
      _ _ ⟨g,ht g⟩ (by simp)]

theorem coind_selected (e : Fin n ⊕ Fin n ≃ Doubled (Fin n)) (p : Nat.Partition n)
    (cartan : Bool) :
    (coind (even _).subtype (selected cartan p)).character = (label e p p).character := by
  cases isEmpty_or_nonempty (Fin n) with
  | inr hn => exact coind_diagonal e p _ (direction_cases cartan)
  | inl hn =>
    funext g
    rw [coind_empty,selected_empty]
    exact congrFun (change_character (half _) e (pairYoung p p)) g

end BMSZ.Counting.Wreath
