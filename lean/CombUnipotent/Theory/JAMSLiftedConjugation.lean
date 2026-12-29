import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.Linarith

/-! # Conjugated paths, real velocities and the remaining signatures -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Matrix

theorem transport_conjugated_path {α : Type} {G H : Type} [Group G] [Group H] (S : Subgroup G)
    (r : S →* H) (p : ℝ → G) (hp : ∀ t, p t ∈ S) (g : S) (U : H → α) (V : G → α)
    (h : ∀ x : S, U (r x) = V x.val) (t : ℝ) :
    U (r g * r ⟨p t, hp t⟩ * (r g)⁻¹) = V (g.val * p t * g.val⁻¹) := by
  rw [← map_inv, ← map_mul, ← map_mul]
  exact h (g * ⟨p t, hp t⟩ * g⁻¹)

end BMSZ.Theory.Paper.JAMS.RankTwo
