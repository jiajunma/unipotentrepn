import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Add

/-! # Root transport and evaluation of the singular Casimir -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Filter Topology

theorem radial_second {V : Type} [AddCommGroup V] [Module ℂ V] (H E F : Module.End ℂ V)
    (Y : V →ₗ[ℂ] ℂ) (b z : ℂ) (h : ∀ v, H (H v) + (2 : ℂ) • H v + (4 : ℂ) • F (E v) = -v)
    (hf : ∀ v, Y (F v) = b ^ 2 * Y (E v) - b * z * Y v) (v : V) :
    Y v + Y (H v) + (Y (H v) + Y (H (H v))) = 4 * z * (b * Y (E v)) - 4 * (b ^ 2 * Y (E (E v))) := by
  have hY := congrArg Y (h v)
  simp only [map_add, map_smul, smul_eq_mul, map_neg] at hY
  rw [hf (E v)] at hY
  linear_combination hY

theorem sum_derivative (f g : ℝ → ℂ) (t : ℝ) (u v : ℂ) (hf : HasDerivAt f u t)
    (hg : HasDerivAt g v t) :
    HasDerivAt (fun s ↦ f s + g s) (u + v) t := by exact hf.add hg

theorem dual_separates_mode {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [SeparatingDual ℂ V] (K : Module.End ℂ V) (w : V) (z : ℂ)
    (h : ∀ L : V →L[ℂ] ℂ, L (K w) = z * L w) :
    K w = z • w := by
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  rw [map_smul, smul_eq_mul]
  exact h L

end BMSZ.Theory.Paper.JAMS.RankTwo
