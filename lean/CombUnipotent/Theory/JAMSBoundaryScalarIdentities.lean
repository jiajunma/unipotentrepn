import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Scalar limits for the normalized boundary coefficient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.RankTwo
open Set Filter Topology

theorem inverse_time_limit :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ ↦ t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h' := (Complex.continuous_ofReal.tendsto 0).comp h
  simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using h'

theorem constant_limit (f : ℝ → ℂ) (a : ℂ) (h : Tendsto (fun t ↦ f t - a) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 a) := by simpa using h.add_const a

theorem continuous_limit_form {V : Type} [AddCommGroup V] [Module ℂ V] [UniformSpace V]
    [IsUniformAddGroup V] [ContinuousSMul ℂ V] [BarrelledSpace ℂ V] (A : ℝ → V →L[ℂ] ℂ)
    (f : V → ℂ) (h : ∀ v, Tendsto (fun t ↦ A t v) atTop (𝓝 (f v))) :
    ∃ L : V →L[ℂ] ℂ, ∀ v, L v = f v := by
  exact ⟨continuousLinearMapOfTendsto A (tendsto_pi_nhds.mpr h : Tendsto (fun t v ↦ A t v) atTop (𝓝 f)), fun v ↦ rfl⟩

end BMSZ.Theory.Paper.JAMS.RankTwo
