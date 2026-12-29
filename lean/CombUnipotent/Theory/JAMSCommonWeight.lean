import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Simultaneous weights and the strictly increasing height function -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Highest
open Module

theorem weight_maximum {n : ℕ} (T : Set (Fin n → ℂ)) (hf : T.Finite) (hne : T.Nonempty)
    (h : (Fin n → ℂ) → ℝ) :
    ∃ μ ∈ T, ∀ ν ∈ T, h ν ≤ h μ := by
  classical
  have hne' : hf.toFinset.Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨x, by simpa only [Set.Finite.mem_toFinset] using hx⟩
  obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image hf.toFinset h hne'
  refine ⟨μ, ?_, ?_⟩
  · simpa only [Set.Finite.mem_toFinset] using hμ
  · intro ν hν
    exact hmax ν (by simpa only [Set.Finite.mem_toFinset] using hν)

theorem height_increases {n : ℕ} (μ : Fin n → ℂ) (i j : Fin n) (h : i < j) :
    (∑ k : Fin n, -(k.val : ℝ) * (μ k).re) <
      ∑ k : Fin n, -(k.val : ℝ) * (μ k + (if k = i then 1 else 0) - (if k = j then 1 else 0)).re := by
  classical
  have hdi : (∑ k : Fin n, if k = i then -(k.val : ℝ) else 0) = -(i.val : ℝ) := by
    simp
  have hdj : (∑ k : Fin n, if k = j then -(k.val : ℝ) else 0) = -(j.val : ℝ) := by
    simp
  have hsum :
      (∑ k : Fin n, -(k.val : ℝ) * (μ k + (if k = i then 1 else 0) - (if k = j then 1 else 0)).re) =
        (∑ k : Fin n, -(k.val : ℝ) * (μ k).re) - (i.val : ℝ) + (j.val : ℝ) := by
    calc
      _ = ∑ k : Fin n, (-(k.val : ℝ) * (μ k).re +
          (if k = i then -(k.val : ℝ) else 0) -
          (if k = j then -(k.val : ℝ) else 0)) := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases hki : k = i
        · subst k
          by_cases hkj : i = j
          · simp [hkj, Complex.add_re, Complex.sub_re] <;> ring
          · simp [hkj, Complex.add_re, Complex.sub_re] <;> ring
        · by_cases hkj : k = j
          · subst k
            simp [hki, Complex.add_re, Complex.sub_re] <;> ring
          · simp [hki, hkj, Complex.add_re, Complex.sub_re] <;> ring
      _ = (∑ k : Fin n, -(k.val : ℝ) * (μ k).re) +
          (∑ k : Fin n, if k = i then -(k.val : ℝ) else 0) -
          (∑ k : Fin n, if k = j then -(k.val : ℝ) else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ k : Fin n, -(k.val : ℝ) * (μ k).re) - (i.val : ℝ) + (j.val : ℝ) := by
        rw [hdi, hdj]
        ring
  have hval : i.val < j.val := h
  have hreal : (i.val : ℝ) < (j.val : ℝ) := (Nat.cast_lt (α := ℝ)).mpr hval
  rw [hsum]
  calc
    (∑ k : Fin n, -(k.val : ℝ) * (μ k).re) <
        (∑ k : Fin n, -(k.val : ℝ) * (μ k).re) + ((j.val : ℝ) - (i.val : ℝ)) :=
      lt_add_of_pos_right _ (sub_pos.mpr hreal)
    _ = (∑ k : Fin n, -(k.val : ℝ) * (μ k).re) - (i.val : ℝ) + (j.val : ℝ) := by
      ring

end BMSZ.Theory.Paper.JAMS.Highest
