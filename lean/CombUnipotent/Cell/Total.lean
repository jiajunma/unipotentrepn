import CombUnipotent.Cell.Walks

/-! # Global truncation is equivalent to truncating every step -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

def target (m : ℕ → ℕ) (N : ℕ) : ℤ :=
  ∑ t ∈ range N, (m t : ℤ) * (m t - 1 : ℤ)

def gap (b : Board) (P Q : Pair) (n : ℕ) : ℤ :=
  twice (range n) (b.score Q) - twice (range n) (b.score P)

def Accepted (b : Board) (m : ℕ → ℕ) (N : ℕ) (Q : Pair) : Prop :=
  ∃ n₀, ∀ n ≥ n₀, gap b (seed b) Q n = target m N

theorem target_step (m : ℕ → ℕ) (N : ℕ) :
    target m (N+1) = target m N + (m N : ℤ)*(m N - 1 : ℤ) :=
  sum_range_succ _ _

theorem gap_add (b : Board) (P Q R : Pair) (n : ℕ) :
    gap b P R n = gap b P Q n + gap b Q R n := by
  unfold gap
  omega

theorem Strips.bound (h : Strips r P Q) (b : Board) :
    ∃ n₀, ∀ n ≥ n₀, (r : ℤ)*(r - 1 : ℤ) ≤ gap b P Q n := by
  refine ⟨(changed b P Q).sup id + 1, fun n hn ↦ ?_⟩
  rw [gap,(h.raises b).score,← h.card b]
  apply truncation_bound
  intro i hi
  have : i ≤ (changed b P Q).sup id := le_sup (f := id) hi
  exact mem_range.mpr (by omega)

namespace Walk

theorem lastStrip (x : Walk b m (N+1) Q) : Strips (m N) (x.shape N) Q := by
  simpa only [x.stop (N+1) le_rfl] using x.strips N (Nat.lt_succ_self _)

theorem bound (x : Walk b m N Q) :
    ∃ n₀, ∀ n ≥ n₀, target m N ≤ gap b (seed b) Q n := by
  induction N generalizing Q with
  | zero =>
    have h := (x.stop 0 le_rfl).symm.trans x.start
    exact ⟨0,fun _ _ ↦ by simp [target,gap,h]⟩
  | succ N ih =>
    obtain ⟨a,ha⟩ := ih x.shorten
    obtain ⟨c,hc⟩ := x.lastStrip.bound b
    refine ⟨max a c,fun n hn ↦ ?_⟩
    rw [target_step,gap_add b _ (x.shape N)]
    exact add_le_add (ha n (by omega)) (hc n (by omega))

theorem split_test (x : Walk b m (N+1) Q) :
    Accepted b m (N+1) Q ↔
    Accepted b m N (x.shape N) ∧ MinDegree b (m N) (x.shape N) Q := by
  change _ ↔ _ ∧ ∃ n₀, ∀ n ≥ n₀, gap b (x.shape N) Q n = _
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨c,hc⟩ := x.shorten.bound
    obtain ⟨d,hd⟩ := x.lastStrip.bound b
    constructor <;> refine ⟨max a (max c d),fun n hn ↦ ?_⟩ <;>
      have ht := ha n (by omega)
    all_goals
      rw [target_step,gap_add b _ (x.shape N)] at ht
      have := hc n (by omega)
      have := hd n (by omega)
      omega
  · rintro ⟨⟨a,ha⟩,⟨c,hc⟩⟩
    refine ⟨max a c,fun n hn ↦ ?_⟩
    rw [target_step,gap_add b _ (x.shape N),ha n (by omega),hc n (by omega)]

theorem test_iff (x : Walk b m N Q) :
    Accepted b m N Q ↔ ∀ t < N, MinDegree b (m t) (x.shape t) (x.shape (t+1)) := by
  induction N generalizing Q with
  | zero =>
    have he := (x.stop 0 le_rfl).symm.trans x.start
    simp [Accepted,gap,target,he]
  | succ N ih =>
    rw [x.split_test,ih x.shorten]
    have he (i : ℕ) (hi : i ≤ N) : x.shorten.shape i = x.shape i := by
      simp only [shorten,min_eq_left hi]
    constructor
    · rintro ⟨ht,hl⟩ i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hs|rfl
      · simpa only [he i hs.le,he (i+1) hs] using ht i hs
      · rw [x.stop (i+1) le_rfl]
        exact hl
    · intro h
      refine ⟨fun i hi ↦ ?_,?_⟩
      · rw [he i hi.le,he (i+1) hi]
        exact h i (by omega)
      · simpa only [x.stop (N+1) le_rfl] using h N (Nat.lt_succ_self _)

end Walk

end

end BMSZ.Counting.Symbols
