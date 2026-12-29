import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.Order.Ring.Int

/-! # Pair the nonzero weights and split the residual zero space

A permutation matching opposite fibres identifies positive and
negative indices. Zero indices fill the remaining pairs and,
in odd dimension, one unpaired line.
-/

noncomputable section

open scoped Classical

namespace BMSZ.Counting.DualGroup

theorem pair_integer_weights {ι : Type*} [Fintype ι] {n d : ℕ}
    (hcard : Fintype.card ι = 2*n+d) (hd : d ≤ 1)
    (w : ι → ℤ) (h : ∀ a : ℤ, Fintype.card {i // w i = a} = Fintype.card {i // w i = -a}) :
    ∃ e : ((Fin n ⊕ Fin n) ⊕ Fin d) ≃ ι,
      (∀ i, w (e (.inl (.inr i))) = - w (e (.inl (.inl i)))) ∧
      ∀ j, w (e (.inr j)) = 0 := by
  -- Match the fibres of w with those of its negative.
  let v : ι → ℤ := fun i => -w i
  let f : ∀ a : ℤ, {i // w i = a} ≃ {i // v i = a} := fun a =>
    Fintype.equivOfCardEq (by
      simpa only [v, neg_eq_iff_eq_neg] using h a)
  let s : ι ≃ ι :=
    (Equiv.sigmaFiberEquiv w).symm.trans
      ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv v))
  have hs (i : ι) : w (s i) = -w i := by
    have hi : -w (s i) = w i := (f (w i) ⟨i, rfl⟩).property
    omega
  have hsi (i : ι) : w (s.symm i) = -w i := by
    have hi := hs (s.symm i)
    rw [s.apply_symm_apply] at hi
    omega

  -- Split the indices first by positivity, then by negativity.
  let P := {i : ι // 0 < w i}
  let R := {i : ι // ¬ 0 < w i}
  let N := {i : R // w i.val < 0}
  let Z := {i : R // ¬ w i.val < 0}
  let split : ((P ⊕ N) ⊕ Z) ≃ ι :=
    (Equiv.sumAssoc P N Z).trans
      ((Equiv.sumCongr (Equiv.refl P)
        (Equiv.sumCompl (fun i : R => w i.val < 0))).trans
          (Equiv.sumCompl (fun i : ι => 0 < w i)))
  have hz (z : Z) : w z.val.val = 0 := by
    have h₁ : ¬ 0 < w z.val.val := z.val.property
    have h₂ : ¬ w z.val.val < 0 := z.property
    omega
  let pn : P ≃ N :=
    { toFun := fun i =>
        ⟨⟨s i.val, by
          have hi : 0 < w i.val := i.property
          rw [hs]
          omega⟩, by
            change w (s i.val) < 0
            rw [hs]
            exact neg_neg_of_pos i.property⟩
      invFun := fun i =>
        ⟨s.symm i.val.val, by
          rw [hsi]
          exact neg_pos.mpr i.property⟩
      left_inv := by
        intro i
        apply Subtype.ext
        exact s.symm_apply_apply i.val
      right_inv := by
        intro i
        apply Subtype.ext
        apply Subtype.ext
        exact s.apply_symm_apply i.val.val }

  -- The zero indices fill both unoccupied halves and the residual block.
  have hc := Fintype.card_congr split
  rw [Fintype.card_sum, Fintype.card_sum, ← Fintype.card_congr pn, hcard] at hc
  have hp : Fintype.card P ≤ n := by omega
  let K := Fin (n - Fintype.card P)
  let a : Fin n ≃ P ⊕ K := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sum]
    change n = Fintype.card P + Fintype.card (Fin (n - Fintype.card P))
    rw [Fintype.card_fin]
    omega)
  let b : ((K ⊕ K) ⊕ Fin d) ≃ Z := Fintype.equivOfCardEq (by
    simp only [K, Fintype.card_sum, Fintype.card_fin]
    omega)

  -- Interleave the two copies of the spare zero coordinates.
  let shuffle : ((P ⊕ K) ⊕ (N ⊕ K)) ≃ ((P ⊕ N) ⊕ (K ⊕ K)) :=
    { toFun := Sum.elim
        (Sum.elim (fun p => .inl (.inl p)) (fun k => .inr (.inl k)))
        (Sum.elim (fun q => .inl (.inr q)) (fun k => .inr (.inr k)))
      invFun := Sum.elim
        (Sum.elim (fun p => .inl (.inl p)) (fun q => .inr (.inl q)))
        (Sum.elim (fun k => .inl (.inr k)) (fun k => .inr (.inr k)))
      left_inv := by
        intro z
        cases z with
        | inl z => cases z <;> rfl
        | inr z => cases z <;> rfl
      right_inv := by
        intro z
        cases z with
        | inl z => cases z <;> rfl
        | inr z => cases z <;> rfl }
  let e : ((Fin n ⊕ Fin n) ⊕ Fin d) ≃ ι :=
    (Equiv.sumCongr
      ((Equiv.sumCongr a (a.trans (Equiv.sumCongr pn (Equiv.refl K)))).trans
        shuffle)
      (Equiv.refl (Fin d))).trans
      ((Equiv.sumAssoc (P ⊕ N) (K ⊕ K) (Fin d)).trans
        ((Equiv.sumCongr (Equiv.refl (P ⊕ N)) b).trans split))
  refine ⟨e, ?_, ?_⟩
  · intro i
    change w (split ((Equiv.sumCongr (Equiv.refl (P ⊕ N)) b)
      ((Equiv.sumAssoc (P ⊕ N) (K ⊕ K) (Fin d))
        (.inl (shuffle (.inr ((Equiv.sumCongr pn (Equiv.refl K)) (a i)))))))) =
      -w (split ((Equiv.sumCongr (Equiv.refl (P ⊕ N)) b)
        ((Equiv.sumAssoc (P ⊕ N) (K ⊕ K) (Fin d))
          (.inl (shuffle (.inl (a i)))))))
    cases a i with
    | inl p => exact hs p.val
    | inr k =>
      change w (b (.inl (.inr k))).val.val = -w (b (.inl (.inl k))).val.val
      rw [hz, hz, neg_zero]
  · intro j
    exact hz (b (.inr j))

end BMSZ.Counting.DualGroup
