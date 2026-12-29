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

theorem slope_of_bounded (f : ℝ → ℂ) (a : ℂ) (hi : Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹) atTop (𝓝 0))
    (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * f t) atTop (𝓝 0) := by
  have hmul := hi.mul h
  rw [zero_mul] at hmul
  exact hmul

theorem character_derivative_zero (z c : ℂ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * z) * c) (z * c) 0 := by
  simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const z).cexp.mul_const c)

theorem leading_relation (f g : ℝ → ℂ) (a c : ℂ) (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 c)) (hz : Tendsto (fun t ↦ f t + g t) atTop (𝓝 0)) :
    c = -a := by
  have h : a + c = 0 := tendsto_nhds_unique (hf.add hg) hz
  calc
    c = a + c - a := by ring
    _ = 0 - a := by rw [h]
    _ = -a := by ring

end BMSZ.Theory.Paper.JAMS.RankTwo
