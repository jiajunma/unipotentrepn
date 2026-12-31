import CombUnipotent.LeviExtension.WindowFactorDelta
import CombUnipotent.LeviExtension.WindowFactorCount
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic

/-! # The occurrence-count expansion follows by finite-sum rearrangement -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] (σ : ℕ → ι) (w : ι → ℂ)

/-- The occurrence-count expansion follows by finite-sum rearrangement. -/
theorem window_factor_sum (n : ℕ) : (∑ k ∈ Finset.range n, w (σ k)) = ∑ i, ((∑ k ∈ Finset.range n, if σ k = i then (1 : ℕ) else 0 : ℕ) : ℂ) * w i := by
  have hA (m : ℕ) (i : ι) :
      ((∑ k ∈ Finset.range m, if σ k = i then (1 : ℕ) else 0 : ℕ) : ℂ) =
        ∑ k ∈ Finset.range m, (if σ k = i then (1 : ℂ) else 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Finset.sum_range_succ, Nat.cast_add]
      rw [ih]
      by_cases h : σ m = i <;> simp [h]
  have hB (k : ℕ) :
      (∑ i : ι, (if σ k = i then (1 : ℂ) else 0) * w i) = w (σ k) := by
    have hp : ∀ i : ι, (if σ k = i then (1 : ℂ) else 0) * w i =
        w (σ k) * (if σ k = i then (1 : ℂ) else 0) := by
      intro i
      by_cases h : σ k = i <;> simp [h]
    have hs : (∑ i : ι, (if σ k = i then (1 : ℂ) else 0)) = 1 := by
      simp
    calc
      (∑ i : ι, (if σ k = i then (1 : ℂ) else 0) * w i) =
          ∑ i : ι, w (σ k) * (if σ k = i then (1 : ℂ) else 0) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hp i
      _ = w (σ k) * (∑ i : ι, (if σ k = i then (1 : ℂ) else 0)) := by
            rw [Finset.mul_sum]
      _ = w (σ k) := by rw [hs, mul_one]
  symm
  calc
    (∑ i : ι, ((∑ k ∈ Finset.range n, if σ k = i then (1 : ℕ) else 0 : ℕ) : ℂ) * w i) =
        ∑ i : ι, (∑ k ∈ Finset.range n, (if σ k = i then (1 : ℂ) else 0)) * w i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [hA]
    _ = ∑ i : ι, ∑ k ∈ Finset.range n,
        (if σ k = i then (1 : ℂ) else 0) * w i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_mul]
    _ = ∑ k ∈ Finset.range n, ∑ i : ι,
        (if σ k = i then (1 : ℂ) else 0) * w i := by
      exact Finset.sum_comm
    _ = ∑ k ∈ Finset.range n, w (σ k) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact hB k

end BMSZ.Theory.LeviExtension.CompactBase
