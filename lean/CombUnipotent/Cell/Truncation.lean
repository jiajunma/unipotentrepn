import CombUnipotent.Cell.Paths
import CombUnipotent.CountingProof.WeylRanks

/-! # The exact equality condition in the symbol formula for Lusztig's a-function -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

variable {s U : Finset ℕ} {f : ℕ → ℤ} {i j : ℕ}

/-- Twice the sum of pairwise minima. The additive constant for the
empty symbol cancels when taking a difference in fixed coordinates. -/
def twice (U : Finset ℕ) (f : ℕ → ℤ) : ℤ :=
  (∑ i ∈ U, ∑ j ∈ U, min (f i) (f j)) - ∑ i ∈ U, f i

def raised (f : ℕ → ℤ) (s : Finset ℕ) (i : ℕ) := f i + (addAt s i : ℤ)

def changeAt (f : ℕ → ℤ) (s : Finset ℕ) (i j : ℕ) :=
  min (raised f s i) (raised f s j) - min (f i) (f j)

def charge (s : Finset ℕ) (i j : ℕ) : ℤ := (addAt s i : ℤ) * (addAt s j : ℤ)

theorem charge_le (f : ℕ → ℤ) (s : Finset ℕ) (i j : ℕ) :
    charge s i j ≤ changeAt f s i j := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;>
    simp [charge,changeAt,raised,addAt,hi,hj]

theorem charge_exact (h : Largest f s) (i j : ℕ) :
    charge s i j = changeAt f s i j := by
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
  · simp [charge,changeAt,raised,addAt,hi,hj]
  · have := h i hi j hj
    simp [charge,changeAt,raised,addAt,hi,hj]; omega
  · have := h j hj i hi
    simp [charge,changeAt,raised,addAt,hi,hj]; omega
  · simp [charge,changeAt,raised,addAt,hi,hj]

theorem charge_cross (hi : i ∈ s) (hj : j ∉ s)
    (h : charge s i j = changeAt f s i j) : f j ≤ f i := by
  simp [charge,changeAt,raised,addAt,hi,hj] at h
  omega

theorem sum_added (h : s ⊆ U) : ∑ i ∈ U, (addAt s i : ℤ) = s.card := by
  simp only [addAt,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr h]

theorem sum_charge (h : s ⊆ U) :
    ∑ i ∈ U, ∑ j ∈ U, charge s i j = (s.card : ℤ) * s.card := by
  rw [← sum_added h,sum_mul_sum]
  rfl

theorem change_total (h : s ⊆ U) (f : ℕ → ℤ) :
    twice U (raised f s) - twice U f =
    (∑ i ∈ U, ∑ j ∈ U, changeAt f s i j) - (s.card : ℤ) := by
  simp only [twice,changeAt,sum_sub_distrib]
  have he : ∑ i ∈ U, raised f s i = (∑ i ∈ U, f i) + (s.card : ℤ) := by
    simp only [raised,sum_add_distrib,sum_added h]
  omega

theorem truncation_bound (h : s ⊆ U) (f : ℕ → ℤ) :
    (s.card : ℤ) * (s.card - 1 : ℤ) ≤ twice U (raised f s) - twice U f := by
  rw [change_total h,mul_sub,mul_one,← sum_charge h]
  exact sub_le_sub (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ charge_le f s i j) le_rfl

theorem top_on (hs : s ⊆ U) (he : (s.card : ℤ) * (s.card - 1 : ℤ) =
    twice U (raised f s) - twice U f) (hi : i ∈ s) (hj : j ∉ s)
    (hj' : j ∈ U) : f j ≤ f i := by
  rw [change_total hs,mul_sub,mul_one,← sum_charge hs,sub_left_inj] at he
  have hi' := (sum_eq_sum_iff_of_le (fun i _ ↦
    sum_le_sum fun j _ ↦ charge_le f s i j)).mp he i (hs hi)
  exact charge_cross hi hj ((sum_eq_sum_iff_of_le (fun j _ ↦
    charge_le f s i j)).mp hi' j hj')

/-- Equality for arbitrary padding, with no genericity requirement at ties. -/
theorem truncation_iff :
    (∀ U, s ⊆ U → (s.card : ℤ) * (s.card - 1 : ℤ) =
      twice U (raised f s) - twice U f) ↔ Largest f s := by
  constructor
  · intro h i hi j hj
    let T := insert j s
    have hs : s ⊆ T := subset_insert _ _
    exact top_on hs (h T hs) hi hj (mem_insert_self _ _)
  · intro h U hu
    rw [change_total hu,mul_sub,mul_one,← sum_charge hu]
    simp only [charge_exact h]

def Truncated (f : ℕ → ℤ) (s : Finset ℕ) : Prop :=
  ∃ n₀, ∀ n ≥ n₀, s ⊆ range n ∧ (s.card : ℤ) * (s.card - 1 : ℤ) =
    twice (range n) (raised f s) - twice (range n) f

theorem truncated_iff : Truncated f s ↔ Largest f s := by
  constructor
  · rintro ⟨n₀,h⟩ i hi j hj
    obtain ⟨hs,he⟩ := h (n₀ + j + 1) (by omega)
    exact top_on hs he hi hj (mem_range.mpr (by omega))
  · intro h
    refine ⟨s.sup id + 1,fun n hn ↦ ?_⟩
    have hs : s ⊆ range n := fun i hi ↦ mem_range.mpr
      (lt_of_le_of_lt (le_sup (f := id) hi) hn)
    exact ⟨hs,truncation_iff.mpr h _ hs⟩

theorem translated (c : ℤ) :
    Truncated (fun i ↦ c + f i) s ↔ Truncated f s := by
  simp [truncated_iff,Largest]

end BMSZ.Counting.Symbols
