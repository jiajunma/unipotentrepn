import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Linarith

/-! # Conjugated paths, real velocities and the remaining signatures -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix

theorem transport_original_path {α : Type} {G H : Type} [Group G] [Group H] (S : Subgroup G)
    (r : S →* H) (p : ℝ → G) (hp : ∀ t, p t ∈ S) (U : H → α) (V : G → α)
    (h : ∀ x : S, U (r x) = V x.val) :
    (fun t ↦ U (r ⟨p t, hp t⟩)) = fun t ↦ V (p t) := by
  funext t
  exact h ⟨p t, hp t⟩

theorem all_small_and_remaining {p : ℕ × ℕ → Prop} (h : p (1, 1))
    (hr : ∀ z : ℕ × ℕ, 0 < z.1 → 0 < z.2 → 3 ≤ z.1 + z.2 → p z)
    (hs : ∀ z : ℕ × ℕ, 0 < z.1 → 0 < z.2 → ¬ 3 ≤ z.1 + z.2 → z = (1, 1)) (z : ℕ × ℕ)
    (hp : 0 < z.1) (hq : 0 < z.2) :
    p z := by
  by_cases h3 : 3 ≤ z.1 + z.2
  · exact hr z hp hq h3
  · rw [hs z hp hq h3]
    exact h

end BMSZ.Theory.Paper.JAMS.RankTwo
