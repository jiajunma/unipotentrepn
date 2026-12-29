import CombUnipotent.Theory.JAMSClassicalSlots

/-! # The reflected open interval and its contribution to the diagonal sum -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
open Finset

theorem first_half_iff {n : ℕ} (i : Fin n) :
    i.val < n / 2 ↔ i < i.rev := by
  change i.val < n / 2 ↔ i.val < i.rev.val
  rw [Fin.val_rev]
  have hi := i.isLt
  omega

theorem reflected_interior {n : ℕ} (i : Fin n) (j : Fin n) :
    j.rev ∈ Ioo i i.rev ↔ j ∈ Ioo i i.rev := by
  simp only [Finset.mem_Ioo, Fin.lt_def, Fin.val_rev]
  omega

theorem interior_count {n : ℕ} (i : Fin n) (hi : i.val < n / 2) :
    ((Ioo i i.rev).card : ℤ) = (n : ℤ) - 2 - 2 * (i.val : ℤ) := by
  rw [Fin.card_Ioo, Fin.val_rev]
  omega

theorem interior_sum {n : ℕ} (d : Fin n → ℂ) (hd : ∀ j : Fin n, d j.rev = -d j) (i : Fin n) :
    (∑ j ∈ Ioo i i.rev, d j) = 0 := by
  have hmem : ∀ j : Fin n, j ∈ Ioo i i.rev → j.rev ∈ Ioo i i.rev := by
    intro j hj
    rw [Finset.mem_Ioo] at hj ⊢
    change i.val < j.val ∧ j.val < i.rev.val at hj
    change i.val < j.rev.val ∧ j.rev.val < i.rev.val
    simp only [Fin.val_rev] at hj ⊢
    omega
  have hsum : (∑ j ∈ Ioo i i.rev, d j) =
      ∑ j ∈ Ioo i i.rev, d j.rev := by
    refine Finset.sum_bij' (fun j _ => j.rev) (fun j _ => j.rev) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact hmem a ha
    · intro b hb
      exact hmem b hb
    · intro a ha
      exact Fin.rev_rev a
    · intro b hb
      exact Fin.rev_rev b
    · intro a ha
      simp only [Fin.rev_rev]
  have hsum' : (∑ j ∈ Ioo i i.rev, d j.rev) =
      ∑ j ∈ Ioo i i.rev, -d j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hd j
  have hneg : (∑ j ∈ Ioo i i.rev, d j) =
      -(∑ j ∈ Ioo i i.rev, d j) := by
    calc
      (∑ j ∈ Ioo i i.rev, d j) =
          ∑ j ∈ Ioo i i.rev, d j.rev := hsum
      _ = ∑ j ∈ Ioo i i.rev, -d j := hsum'
      _ = -(∑ j ∈ Ioo i i.rev, d j) := by
        rw [Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * (∑ j ∈ Ioo i i.rev, d j) = 0 := by
    rw [two_mul, ← eq_neg_iff_add_eq_zero]
    exact hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem classicalSlots_sum {f : Family} {n : ℕ} (d : Fin n → ℂ) :
    (∑ p ∈ classicalSlots f n, (d p.1 - d p.2)) = ∑ i : Fin n, ∑ j ∈ classicalColumns f i, (d i
      - d j) := by
  classical
  unfold classicalSlots
  rw [Finset.sum_filter]
  have hU : (Finset.univ : Finset (Fin n × Fin n)) =
      (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) := by
    ext p
    simp
  rw [hU, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext j; simp) (fun j _ => rfl)

theorem mem_classicalSlots {f : Family} {n : ℕ} (i j : Fin n) :
    (i,j) ∈ classicalSlots f n ↔ i < j ∧ (j < i.rev ∨ (f = .symplectic ∧ j = i.rev)) := by
  have ii : (i, j) ∈ classicalSlots f n ↔ j ∈ classicalColumns f i := by
    unfold classicalSlots
    constructor
    · intro h
      exact (Finset.mem_filter.mp h).2
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  rw [ii]
  unfold classicalColumns
  by_cases hc : f = .symplectic ∧ i < i.rev
  · rw [if_pos hc, Finset.mem_insert, Finset.mem_Ioo]
    constructor
    · rintro (rfl | ⟨hij, hj⟩)
      · exact ⟨hc.2, Or.inr ⟨hc.1, rfl⟩⟩
      · exact ⟨hij, Or.inl hj⟩
    · rintro ⟨hij, hj | ⟨_, hj⟩⟩
      · exact Or.inr ⟨hij, hj⟩
      · exact Or.inl hj
  · rw [if_neg hc, Finset.mem_Ioo]
    constructor
    · rintro ⟨hij, hj⟩
      exact ⟨hij, Or.inl hj⟩
    · rintro ⟨hij, hj | ⟨hf, hj⟩⟩
      · exact ⟨hij, hj⟩
      · exact (hc ⟨hf, hj ▸ hij⟩).elim

end BMSZ.Theory.Paper.JAMS.Family
