import CombUnipotent.Annihilator.RegularPerturbation
import CombUnipotent.Annihilator.CyclicWeightSum
import CombUnipotent.Annihilator.Generators

/-! # Freeness after preserving signs on all vanishing roots
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

variable [Fintype R.weyl]

theorem pairing_finite_sum {ι : Type} (s : Finset ι) (f : ι → B.Weight) (y : B.Weight) :
    R.pairing (∑ i ∈ s, f i) y = ∑ i ∈ s, R.pairing (f i) y := by
  induction s using Finset.induction_on with
  | empty => simp [pairing]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, R.pairing_add, ih]

/-- A stabilizer element preserving the positive vanishing roots
fixes a regular perturbation of the original weight. -/
theorem fixed_by_signs (z : B.Weight) (g : R.weyl) (hg : g.val z = z)
    (x : B.Weight) (hx : ∀ a : R.positive, 0 < R.pairing a.val x)
    (hs : ∀ a : R.positive, z (R.coroot a.val) = 0 →
      ∃ b : R.positive, z (R.coroot b.val) = 0 ∧ g.val a.val = b.val) :
    g = 1 := by
  let n := orderOf g
  let p := ∑ i ∈ Finset.range n, ((g⁻¹)^i).val x
  have hfix : g.val p = p := by
    have hh : (g⁻¹).val p = p := R.cyclic_sum_fixed g⁻¹ x n (by
      rw [inv_pow, show g^n = 1 from pow_orderOf_eq_one g, inv_one])
    exact (congrArg g.val hh).symm.trans (g.val.apply_symm_apply p)
  have hp (a : R.positive) (ha : z (R.coroot a.val) = 0) : p (R.coroot a.val) ≠ 0 := by
    have step (i : ℕ) :
        ∃ b : R.positive, z (R.coroot b.val) = 0 ∧ (g^i).val a.val = b.val := by
      induction i with
      | zero => exact ⟨a, ha, by rw [pow_zero]; rfl⟩
      | succ i ih =>
        obtain ⟨b, hb, he⟩ := ih
        obtain ⟨c, hc, hc'⟩ := hs b hb
        refine ⟨c, hc, ?_⟩
        rw [pow_succ']
        change g.val ((g^i).val a.val) = c.val
        rwa [he]
    have hpos : 0 < R.pairing p a.val := by
      unfold p
      rw [R.pairing_finite_sum]
      apply Finset.sum_pos _ (Finset.nonempty_range_iff.mpr (orderOf_pos g).ne')
      intro i _
      obtain ⟨b, _, he⟩ := step i
      rw [inv_pow, ← R.pairing_inv _ _ (g^i), he,
        show (g^i).val (((g^i)⁻¹).val x) = x from (g^i).val.apply_symm_apply x, R.pairing_comm]
      exact hx b
    intro e
    have he := R.pairing_reflect p a 0 (by simpa using e)
    norm_num at he
    linarith
  obtain ⟨t, ht⟩ := R.regular_perturbation z p hp
  exact R.regular_fixed _ ht g (by rw [map_add, map_smul, hg, hfix])

end BMSZ.Counting.Continuation.AV.Flag.Roots
