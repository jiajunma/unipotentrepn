import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Order.Bounds.Basic

/-! # Finite support and lower indices under integer degree offsets -/

namespace BMSZ.AC.Filtered.Natural
open scoped Classical

theorem restrict_tail {X : Type} [Zero X] (j : ℤ) (z : ℤ → X) (hz : (Function.support z).Finite) :
  ∃ m : ℕ, ∀ n : ℕ, m ≤ n → z ((n : ℤ) + j) = 0 :=
  by
    obtain ⟨b, hb⟩ := hz.bddAbove
    refine ⟨(b - j + 1).toNat, fun n hn ↦ ?_⟩
    by_contra h
    have hle : (n : ℤ) + j ≤ b := hb h
    omega

theorem extend_finite {X : Type} [Zero X] (j : ℤ) (z : ℕ → X) (h₀ : z 0 = 0)
    (hz : ∃ m : ℕ, ∀ n : ℕ, m ≤ n → z n = 0) :
  (Function.support (fun i : ℤ ↦ z (i-j).toNat)).Finite :=
  by
    obtain ⟨m, hm⟩ := hz
    refine (Set.finite_Icc j ((m : ℤ) + j)).subset (fun i hi => ?_)
    rw [Function.mem_support] at hi
    rw [Set.mem_Icc]
    constructor
    · by_contra h
      have hto : (i - j).toNat = 0 := by omega
      exact hi (by simpa [hto] using h₀)
    · by_contra h
      have hmi : m ≤ (i - j).toNat := by omega
      exact hi (hm _ hmi)

theorem lower_indices {X : Type} [Zero X] (j : ℤ) (z : ℤ → X) (hz : ∀ i : ℤ, i ≤ j → z i = 0)
    (p : ℕ → X → Prop) (hp : ∀ n, p n 0) :
  (∀ i : ℤ, p (i-1-j).toNat (z i)) ↔
      ∀ n : ℕ, p n (z ((n : ℤ) + 1 + j)) :=
  by
    constructor
    · intro h n
      have h' := h ((n : ℤ) + 1 + j)
      have hidx : (((n : ℤ) + 1 + j - 1 - j).toNat) = n := by omega
      rw [hidx] at h'
      exact h'
    · intro h i
      by_cases hi : i ≤ j
      · rw [hz i hi]
        exact hp _
      · have h' := h (i - 1 - j).toNat
        have hidx : (((i - 1 - j).toNat : ℤ) + 1 + j) = i := by omega
        rw [hidx] at h'
        exact h'

end BMSZ.AC.Filtered.Natural
