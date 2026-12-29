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

theorem lower_coefficient {V : Type} [AddCommGroup V] [Module ℂ V] (A K F E : Module.End ℂ V)
    (l : V →ₗ[ℂ] ℂ) (b z c : ℂ) (hl : ∀ v, l (K v) = z * l v)
    (h : ∀ v, A (F v) = b ^ 2 • A (E v) - b • K (A v)) (v : V) :
    c * l (A (F v)) = b ^ 2 * (c * l (A (E v))) - b * z * (c * l (A v)) := by
  rw [h v, map_sub]
  simp only [map_smul, smul_eq_mul, hl]
  ring

theorem mode_second {V : Type} [AddCommGroup V] [Module ℂ V] (H K E F : Module.End ℂ V)
    (Y : V →ₗ[ℂ] ℂ) (b z : ℂ) (hk : ∀ v, K v = E v - F v) (hb : ∀ v, K (E v) - E (K v) = H v)
    (hf : ∀ v, Y (F v) = b ^ 2 * Y (E v) - b * z * Y v) (w : V) (hw : K w = z • w) :
    (1 - b ^ 2) * Y (E (E w)) = (1 - b) * z * Y (E w) + (Y w + Y (H w)) - Y w := by
  have h := hb w
  rw [hk (E w), hw] at h
  have hY := congrArg Y h
  simp only [map_sub, map_smul, smul_eq_mul] at hY
  rw [hf (E w)] at hY
  linear_combination hY

theorem limit_kills_lower {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (A : ℝ → V →L[ℂ] ℂ) (L : V →L[ℂ] ℂ) (F : Module.End ℂ V)
    (hl : ∀ v, Tendsto (fun t ↦ A t v) atTop (𝓝 (L v)))
    (hk : ∀ v, Tendsto (fun t ↦ A t (F v)) atTop (𝓝 0)) (v : V) :
    L (F v) = 0 := by
  exact tendsto_nhds_unique (hl (F v)) (hk v)

end BMSZ.Theory.Paper.JAMS.RankTwo
