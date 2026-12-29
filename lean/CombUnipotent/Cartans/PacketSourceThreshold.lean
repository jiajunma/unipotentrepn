import CombUnipotent.Cartans.PacketSourceDegree

/-! # The threshold as the positive root count of the weight stabilizer -/

noncomputable section

namespace BMSZ.Theory.Packet.Source
open scoped Classical
open Counting Counting.Continuation Counting.JInduction Counting.Symbols
open DualPart DualPart.Weyl Orbit


open Finset

/-- The ordered-symbol formula for a weakly decreasing list of entries. -/
theorem twice_sorted {f : ℕ → ℤ} (hf : Antitone f) (n : ℕ) :
    twice (range n) f = ∑ i ∈ range n, 2 * i * f i := by
  induction n with
  | zero => simp [twice]
  | succ n ih =>
    have e (i : ℕ) (hi : i ∈ range n) : min (f i) (f n) = f n :=
      min_eq_right (hf (mem_range.mp hi).le)
    have eq : ∑ i ∈ range n, min (f n) (f i) = n * f n := by
      rw [sum_congr rfl (fun i hi ↦ (min_comm _ _).trans (e i hi)),sum_const,
        card_range,nsmul_eq_mul]
    rw [sum_range_succ (f := fun i ↦ 2 * (i : ℤ) * f i),← ih]
    unfold twice
    rw [sum_range_succ,sum_range_succ,sum_range_succ,eq,min_self]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib,sum_congr rfl e,sum_const,card_range,nsmul_eq_mul]
    ring

theorem seed_sorted (b : Board) : Antitone (b.score (seed b)) := by
  intro i j hij
  cases hb : b.full <;>
    simp [Board.score,Board.flat,seed,singleRow_col,empty_col,hb] <;>
    split_ifs <;> omega

theorem empty_sorted (b : Board) : Antitone (b.score (⊥,⊥)) := by
  intro i j hij
  exact pad_min b _ j (by simp [width,empty_len]) i hij

theorem seed_partial (b : Board) (n : ℕ) (hn : n ≤ b.k) :
    ∑ i ∈ range (2*n), 2 * (i : ℤ) * (b.flat (seed b) i : ℤ) =
      2 * n * ((n : ℤ) - 1 + b.full.toNat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : n < b.k := hn
    rw [show 2*(n+1) = 2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih h.le]
    have hd : (2*n+1)/2 = n := by omega
    cases hb : b.full <;>
      simp [Board.flat,seed,singleRow_col,empty_col,hb,Nat.add_mod,hd,h] <;> ring

theorem degree_seed (b : Board) :
    degree b (seed b) = 2 * b.k * ((b.k : ℤ) - 1 + b.full.toNat) := by
  have hw : width (seed b) = b.k := by simp [width,seed,singleRow_len,empty_len]
  rw [← degree_eq b _ (2*b.k) (by rw [hw]),gap,twice_sorted (seed_sorted b),
    twice_sorted (empty_sorted b),← sum_sub_distrib,← seed_partial b b.k le_rfl]
  apply sum_congr rfl
  intro i _
  rw [← mul_sub]
  congr 1
  simp [Board.score,Board.flat,empty_col]

/-- The signed block has k² positive roots in defect one and k(k−1)
in defect zero. Each equal nonzero weight block contributes a binomial. -/
theorem floor_formula (c : Component) : floor c =
    2 * c.b.k * ((c.b.k : ℤ) - 1 + c.b.full.toNat) +
      ∑ t ∈ range (halves c.rows 0),
        (factors c.rows t : ℤ) * ((factors c.rows t : ℤ) - 1) := by
  rw [floor,degree_seed,Symbols.target]

end BMSZ.Theory.Packet.Source
