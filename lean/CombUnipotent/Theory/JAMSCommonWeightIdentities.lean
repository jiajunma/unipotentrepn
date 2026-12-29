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

theorem weight_sum_zero {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (H : Fin n → Module.End ℂ V) (μ : Fin n → ℂ) (v : V) (hv : v ≠ 0)
    (hw : ∀ k, H k v = μ k • v) (hz : (∑ k, H k v) = 0) :
    ∑ k, μ k = 0 := by
  have hsum : (∑ k, μ k) • v = 0 := by
    calc
      (∑ k, μ k) • v = ∑ k, μ k • v := by rw [Finset.sum_smul]
      _ = ∑ k, H k v := Finset.sum_congr rfl fun k _ => (hw k).symm
      _ = 0 := hz
  rcases smul_eq_zero.mp hsum with h | h
  · exact h
  · exact (hv h).elim

end BMSZ.Theory.Paper.JAMS.Highest
