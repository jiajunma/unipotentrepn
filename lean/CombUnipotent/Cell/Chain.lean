import CombUnipotent.Cell.Strips

/-! # Pieri chains for the sign twist of truncated induction -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

open DualPart.Weyl

/-- The sign on the residual group, after the global sign twist, is
trivial. Every symmetric-group step adds horizontal strips of total
size m(t). Its a-value is computed before the twist. -/
@[ext] structure Chain (b : Board) (m : ℕ → ℕ) where
  shape : ℕ → Pair
  start : Reads b (fun _ ↦ 0) (shape 0)
  strips : ∀ t, Strips (m t) (shape t) (shape (t+1))
  minimal : ∀ t, MinDegree b (m t) (shape t) (shape (t+1))

variable {b : Board} {m d : ℕ → ℕ} {N : ℕ} {P : Pair}

namespace Chain
variable (c : Chain b m)

def increases (t i : ℕ) := b.flat (c.shape t) i - b.baseline i

theorem above (t i : ℕ) : b.baseline i ≤ b.flat (c.shape t) i := by
  induction t with
  | zero => rw [reads_iff.mp c.start]; omega
  | succ t ih => rw [(c.strips t).raises b i]; omega

theorem reads (t : ℕ) : Reads b (c.increases t) (c.shape t) := by
  rw [reads_iff]
  exact fun i ↦ (Nat.add_sub_of_le (c.above t i)).symm

def path : Path b.entry m where
  added := c.increases
  take t := changed b (c.shape t) (c.shape (t+1))
  start := by
    funext i
    rw [increases,reads_iff.mp c.start]
    omega
  step t i := by
    have := c.above t i
    rw [increases,increases,(c.strips t).raises b i]
    omega
  size t := (c.strips t).card b
  top t := by
    rw [← (c.reads t).score,← ((c.strips t).raises b).minimal,(c.strips t).card]
    exact c.minimal t

theorem path_reads (t : ℕ) : Reads b (c.path.added t) (c.shape t) := c.reads t

theorem path_injective : Function.Injective (path (b := b) (m := m)) := by
  intro c e he
  apply Chain.ext
  funext t
  have hh := c.path_reads t
  rw [he] at hh
  exact hh.unique (e.path_reads t)

theorem end_injective (h : Widths m d) : Function.Injective
    (fun x : Chain b m ↦ x.shape (d 0)) := by
  intro x y he
  have hx := x.path_reads (d 0)
  rw [show x.shape (d 0) = y.shape (d 0) from he] at hx
  have hy := y.path_reads (d 0)
  exact path_injective (Path.final_injective b.twoRows h
    (b.read_injective (hx.1.trans hy.1.symm) (hx.2.trans hy.2.symm)))

end Chain

namespace Path

theorem bounded (x : Path b.entry m) (h : Widths m d) (t i : ℕ) :
    x.added t i ≤ x.added (d 0) i := by
  by_cases ht : t ≤ d 0
  · have ha : Monotone (fun u ↦ x.added u i) := by
      apply monotone_nat_of_le_succ
      intro u
      rw [x.step]
      exact Nat.le_add_right _ _
    exact ha ht
  · have hz : d 0 ≤ t := le_of_not_ge ht
    clear ht
    induction t,hz using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      have he : x.take t = ∅ := card_eq_zero.mp ((x.size t).trans
        (Nat.eq_zero_of_not_pos (mt (h t 0).mp ht.not_gt)))
      rw [x.step,he]
      simpa [addAt] using ih

def intermediate (x : Path b.entry m) (P : Pair) (t : ℕ) : Pair :=
  (Bad.cut P.1 (b.L (x.added t)) (b.left_decreasing x t),
   Bad.cut P.2 (b.R (x.added t)) (b.right_decreasing x t))

theorem read_intermediate (x : Path b.entry m) (h : Widths m d)
    (hf : Reads b (x.added (d 0)) P) (t : ℕ) :
    Reads b (x.added t) (x.intermediate P t) := by
  constructor
  · funext i
    have he : b.L (x.added t) i ≤ P.1.colLen i := by
      rw [← hf.1,Board.L,Board.L]
      exact Nat.add_le_add_left (x.bounded h _ _) _
    exact (Bad.cut_col (b.left_decreasing x t) he).symm
  · funext i
    have he : b.R (x.added t) i ≤ P.2.colLen i := by
      rw [← hf.2]
      exact x.bounded h _ _
    exact (Bad.cut_col (b.right_decreasing x t) he).symm

theorem passes (x : Path b.entry m) (h : Widths m d)
    (hf : Reads b (x.added (d 0)) P) (t : ℕ) :
    Raises b (x.intermediate P t) (x.intermediate P (t+1)) (x.take t) := by
  intro i
  rw [reads_iff.mp (x.read_intermediate h hf _),reads_iff.mp (x.read_intermediate h hf _),
    x.step,add_assoc]

def toChain (x : Path b.entry m) (h : Widths m d) (hf : Reads b (x.added (d 0)) P) :
    Chain b m where
  shape := x.intermediate P
  start := by simpa only [x.start] using x.read_intermediate h hf 0
  strips t := by rw [← x.size t]; exact (x.passes h hf t).strips
  minimal t := by
    rw [← x.size t,(x.passes h hf t).minimal,(x.read_intermediate h hf t).score]
    exact x.top t

theorem toChain_end (x : Path b.entry m) (h : Widths m d) (hf : Reads b (x.added (d 0)) P) :
    (x.toChain h hf).shape (d 0) = P := (x.read_intermediate h hf _).unique hf

end Path

end BMSZ.Counting.Symbols
