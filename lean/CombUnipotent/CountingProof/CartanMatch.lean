import CombUnipotent.CountingProof.CartanReindex
import CombUnipotent.CountingProof.WeylCharacters

/-! # Recover a signed matching from the paired weight multiplicities -/

noncomputable section

namespace BMSZ.Counting.DualGroup

open Module SignedPerm
open scoped Classical

variable {n d : ℕ}

theorem match_paired {x y : Fin n → ℤ}
    (h : ∀ a, Fintype.card {i : Paired n d // pairedWeight x i = a} =
      Fintype.card {i : Paired n d // pairedWeight y i = a}) :
    ∃ g : SignedPerm (Fin n), Roots.Sends g x y := by
  -- Match the full lists within each integer weight.
  let E (a : ℤ) : {i : Paired n d // pairedWeight x i = a} ≃
      {i : Paired n d // pairedWeight y i = a} :=
    Fintype.equivOfCardEq (h a)
  let e : Paired n d ≃ Paired n d :=
    Equiv.ofFiberEquiv (f := pairedWeight x) (g := pairedWeight y) E
  have he (i : Paired n d) : pairedWeight y (e i) = pairedWeight x i :=
    (E (pairedWeight x i) ⟨i, rfl⟩).property
  -- Each absolute weight occurs twice, with the same extra zeros on both sides.
  have hc (k : ℕ) :
      Fintype.card {i : Fin n // (x i).natAbs = k} =
      Fintype.card {i : Fin n // (y i).natAbs = k} := by
    have hs :
        (∑ i : Paired n d, if (pairedWeight x i).natAbs = k then 1 else 0 : ℕ) =
        (∑ i : Paired n d, if (pairedWeight y i).natAbs = k then 1 else 0 : ℕ) := by
      refine Fintype.sum_equiv e _ _ ?_
      intro i
      rw [he]
    simp only [Fintype.sum_sum_type, pairedWeight, Sum.elim_inl, Sum.elim_inr,
      Pi.neg_apply, Int.natAbs_neg] at hs
    have hs' :
        (∑ i : Fin n, if (x i).natAbs = k then 1 else 0 : ℕ) =
        (∑ i : Fin n, if (y i).natAbs = k then 1 else 0 : ℕ) := by
      have h2 := Nat.add_right_cancel hs
      change (∑ i : Fin n, if (x i).natAbs = k then 1 else 0 : ℕ) + (∑ i : Fin n, if (x i).natAbs = k then 1 else 0 : ℕ) =
        (∑ i : Fin n, if (y i).natAbs = k then 1 else 0 : ℕ) + (∑ i : Fin n, if (y i).natAbs = k then 1 else 0 : ℕ) at h2
      rw [← two_mul, ← two_mul] at h2
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h2
    simpa only [Finset.sum_boole, Fintype.card_subtype, Nat.cast_id] using hs'
  -- Match the original coordinates by absolute weight and recover their signs.
  let F (k : ℕ) : {i : Fin n // (x i).natAbs = k} ≃
      {i : Fin n // (y i).natAbs = k} :=
    Fintype.equivOfCardEq (hc k)
  let p : Equiv.Perm (Fin n) :=
    Equiv.ofFiberEquiv (f := fun i => (x i).natAbs)
      (g := fun i => (y i).natAbs) F
  have hp (i : Fin n) : (y (p i)).natAbs = (x i).natAbs :=
    (F (x i).natAbs ⟨i, rfl⟩).property
  refine ⟨⟨p, fun i => if y (p i) = x i then 1 else -1, ?_⟩, ?_⟩
  · intro i
    split <;> simp
  · intro i
    change (y (p i) : ℂ) = (if y (p i) = x i then 1 else -1 : ℂ) * x i
    by_cases hi : y (p i) = x i
    · rw [ite_eq_left hi, one_mul, hi]
    · have hn : y (p i) = -x i :=
        (Int.natAbs_eq_natAbs_iff.mp (hp i)).resolve_left hi
      rw [ite_eq_right hi, neg_one_mul, hn, Int.cast_neg]

end BMSZ.Counting.DualGroup

end
