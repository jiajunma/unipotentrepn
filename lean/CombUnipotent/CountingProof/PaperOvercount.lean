import CombUnipotent.CountingProof.PaperCount

/-! # The effect of the omitted common-dot condition on an ordered real form -/

namespace BMSZ.Counting.Cells
open Analysis (Kind)
open DualPart Orbit
variable {xs : DualPart} {s : Kind} {z : Signs}

/-- Use exactly the three printed conditions of Definition 8.5 in (8.15). -/
def Unmatched (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) : Type :=
  if Relevant xs s z i then
    Bad.Printed (badDiagram h) s × All (good xs s) s (reduced xs s z)
  else Empty

instance (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Finite (Unmatched h z i) := by
  unfold Unmatched
  split
  · have ht : Finite (All (good xs s) s (reduced xs s z)) := finiteAll (s := s) h.good (reduced xs s z)
    have hu := Finite.of_equiv _ (Bad.printedEquiv (badDiagram h) s).symm
    infer_instance
  · infer_instance

theorem bad_empty_iff (h : DualOrbit xs (root s)) :
    badDiagram h = ⊥ ↔ bad xs s = [] := by
  rw [Bad.empty_iff_cols]
  have col (j : ℕ) : (badDiagram h).colLen j = (bad xs s).getD j 0 :=
    column_diagram (xs := bad xs s) h.gl_sorted j
  simp only [col]
  constructor
  · intro hz
    have hz0 := hz 0
    have hp : ∀ k ∈ bad xs s, 0 < k := fun k hk ↦ (h.gl k hk).1
    cases he : bad xs s with
    | nil => rfl
    | cons k ks =>
      rw [he] at hp hz0
      exact ((hp k List.mem_cons_self).ne' hz0).elim
  · rintro he j
    rw [he]
    rfl

theorem unmatched_card (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Nat.card (Unmatched h z i) =
      if Relevant xs s z i then
        Nat.card (Bad.Raw (badDiagram h) s) * goodCount (good xs s) s (reduced xs s z)
      else 0 := by
  unfold Unmatched
  split
  · rw [Nat.card_prod, Nat.card_congr (Bad.printedEquiv _ _),
      ← Nat.card_congr (allEquiv (xs := good xs s) (s := s) h.good _),
      card_family (dp := good xs s) (s := s) h.good]
  · simp

private theorem gl_pos (ys : DualPart) (t : Kind) : 0 < Bad.glCount ys t := by
  unfold Bad.glCount
  split
  · exact Finset.prod_pos fun _ _ ↦ Nat.succ_pos _
  · exact Nat.zero_lt_one

/-- The overcount can disappear on a real form with no good paintings. -/
theorem overcount_iff (h : DualOrbit xs (root s)) (hz : Form xs s z) (i : Branch) :
    count xs s z i < Nat.card (Unmatched h z i) ↔
      Supported xs s z i ∧ bad xs s ≠ [] ∧ quaternionic s = false := by
  rw [← count_positive_iff h hz i, ne_eq, ← bad_empty_iff h, count_eq h, mixedCount, unmatched_card]
  split
  · rw [Nat.mul_pos_iff_of_pos_left (gl_pos _ _)]
    by_cases hpos : 0 < goodCount (good xs s) s (reduced xs s z)
    · rw [Nat.mul_lt_mul_right hpos, and_iff_right hpos]
      exact Bad.count_lt_raw_iff h.gl_sorted (Bad.valid_gl h)
    · simp [Nat.eq_zero_of_not_pos hpos]
  · simp

theorem scale_error (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    Nat.card (Unmatched h z i) * Bad.glCount (bad xs s) s =
      count xs s z i * Nat.card (Bad.Raw (badDiagram h) s) := by
  rw [unmatched_card, count_eq h, mixedCount]
  split
  · ac_rfl
  · simp

theorem le_unmatched (h : DualOrbit xs (root s)) (z : Signs) (i : Branch) :
    count xs s z i ≤ Nat.card (Unmatched h z i) := by
  rw [unmatched_card, count_eq h, mixedCount]
  split
  · apply Nat.mul_le_mul_right
    by_cases ht : badDiagram h = ⊥ ∨ quaternionic s
    · exact ((Bad.raw_eq_count_iff h.gl_sorted (Bad.valid_gl h)).mpr ht).symm.le
    · push Not at ht
      exact ((Bad.count_lt_raw_iff h.gl_sorted (Bad.valid_gl h)).mpr
        ⟨ht.1, Bool.eq_false_iff.mpr ht.2⟩).le
  · exact le_rfl

theorem unaffected_iff (h : DualOrbit xs (root s)) (hz : Form xs s z) (i : Branch) :
    Nat.card (Unmatched h z i) = count xs s z i ↔
      ¬ Supported xs s z i ∨ bad xs s = [] ∨ quaternionic s := by
  rw [Nat.le_antisymm_iff, and_iff_left (le_unmatched h z i),
    ← not_lt, overcount_iff h hz]
  by_cases hs : Supported xs s z i <;> cases quaternionic s <;> simp [hs]

theorem unmatched_nonempty (h : DualOrbit xs (root s)) (hz : Form xs s z) (i : Branch) :
    Nonempty (Unmatched h z i) ↔ Supported xs s z i := by
  rw [← count_positive_iff h hz i]
  have hiff : 0 < Nat.card (Unmatched h z i) ↔ Nonempty (Unmatched h z i) := by
    rw [Nat.card_pos_iff, and_iff_left (inferInstance : Finite _)]
  rw [← hiff]
  refine ⟨fun hu ↦ ?_, fun he ↦ he.trans_le (le_unmatched h z i)⟩
  have hpos := Nat.mul_pos hu (gl_pos (bad xs s) s)
  rw [scale_error] at hpos
  exact (Nat.pos_of_mul_pos_right hpos)

end BMSZ.Counting.Cells
