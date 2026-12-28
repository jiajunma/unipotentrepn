import CombUnipotent.Theory.GoodIntegralJetLimit

/-! # A direction acting on vector-valued functions via its evaluations -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical

namespace Directional

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W]

theorem quotient_limit {f : ℝ → ℂ} {z : ℂ} (h : HasDerivAt f z 0) :
    Tendsto (delta f) atTop (𝓝 z) := by
  have ht : Tendsto step atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨step_lim,Eventually.of_forall fun n ↦ (step_pos n).ne'⟩
  unfold delta
  simpa only [Function.comp_def,zero_add,smul_eq_mul,Complex.real_smul,Complex.ofReal_inv]
    using h.tendsto_slope_zero.comp ht

theorem point_derivative {I : Type*} (e : I → W →L[ℂ] ℂ)
    (he : ∀ x y, (∀ i, e i x = e i y) → x = y) (u : ℝ → W →L[ℂ] W)
    (h : ∀ w, ∃ v, ∀ i, HasDerivAt (fun t ↦ e i (u t w)) (e i v) 0) :
    ∃ D : W →L[ℂ] W, ∀ w i, HasDerivAt (fun t ↦ e i (u t w)) (e i (D w)) 0 := by
  let f (n : ℕ) := (step n : ℂ)⁻¹ • (u (step n) - u 0)
  have hf (w : W) (i : I) : (fun n ↦ e i (f n w)) = delta (fun t ↦ e i (u t w)) := by
    funext n
    change e i ((step n : ℂ)⁻¹ • (u (step n) w - u 0 w)) = _
    rw [map_smul,map_sub]
    rfl
  obtain ⟨D,hD⟩ := operator_limit e he f (by
    intro w
    obtain ⟨v,hv⟩ := h w
    exact ⟨v,fun i ↦ by rw [hf]; exact quotient_limit (hv i)⟩)
  refine ⟨D,fun w i ↦ ?_⟩
  obtain ⟨v,hv⟩ := h w
  have a := hD w i
  rw [hf] at a
  rw [tendsto_nhds_unique a (quotient_limit (hv i))]
  exact hv i

end Directional

end BMSZ.Theory.GoodIntegral
