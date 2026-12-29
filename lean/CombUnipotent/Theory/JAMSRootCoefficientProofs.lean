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

theorem root_transport {V : Type} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V)
    (K E F : Module.End ℂ V) (b : ℂ) (hk : ∀ v, K v = E v - F v)
    (he : ∀ v, E (A v) = b • A (E v)) (hf : ∀ v, A (F v) = b • F (A v)) (v : V) :
    A (F v) = b ^ 2 • A (E v) - b • K (A v) := by
  rw [hf v, hk (A v), he v, pow_two, smul_sub, mul_smul, sub_sub_cancel]

theorem mode_first {V : Type} [AddCommGroup V] [Module ℂ V] (K E F : Module.End ℂ V)
    (Y : V →ₗ[ℂ] ℂ) (b z : ℂ) (hk : ∀ v, K v = E v - F v)
    (hf : ∀ v, Y (F v) = b ^ 2 * Y (E v) - b * z * Y v) (w : V) (hw : K w = z • w) :
    (1 - b ^ 2) * Y (E w) = (1 - b) * z * Y w := by
  have h := congrArg Y hw
  rw [hk w, map_sub, hf w, map_smul, smul_eq_mul] at h
  linear_combination h

theorem contracting_limit (f g : ℝ → ℂ) (z : ℂ) (hf : Filter.Tendsto f Filter.atTop (𝓝 0))
    (hg : Filter.Tendsto g Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun t ↦ f t - z * g t) Filter.atTop (𝓝 0) := by
  simpa only [mul_zero, sub_zero] using hf.sub (hg.const_mul z)

end BMSZ.Theory.Paper.JAMS.RankTwo
