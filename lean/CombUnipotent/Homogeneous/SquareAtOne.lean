import CombUnipotent.Analysis.IntegralLeviVelocity

/-! # Taking the derivative of a square on the branch through one -/

noncomputable section
namespace BMSZ.Homogeneous
open Filter
open scoped Topology

variable {u : ℂ → ℂ}

theorem continuous_of_square (hu : u 0 = 1) (hr : ∀ z, 0 ≤ (u z).re)
    (h : ContinuousAt (fun z ↦ (u z)^2) 0) : ContinuousAt u 0 := by
  rw [Metric.continuousAt_iff] at *
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := h ε hε
  refine ⟨δ,hδ,fun z hz ↦ ?_⟩
  have h₁ : 1 ≤ ‖u z + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re,Complex.one_re]
    exact le_add_of_nonneg_left (hr z)
  specialize h hz
  rw [dist_eq_norm,hu,one_pow] at h
  rw [dist_eq_norm,hu]
  refine lt_of_le_of_lt ?_ h
  calc
    ‖u z - 1‖ ≤ ‖u z - 1‖ * ‖u z + 1‖ := le_mul_of_one_le_right (norm_nonneg _) h₁
    _ = ‖u z ^ 2 - 1‖ := by rw [← norm_mul]; congr 1; ring

theorem derivative_square_iff (hu : u 0 = 1) (hc : ContinuousAt u 0) (a : ℂ) :
    HasDerivAt (fun z ↦ u z ^ 2) a 0 ↔ HasDerivAt u (a / 2) 0 := by
  constructor
  · intro hs
    rw [hasDerivAt_iff_tendsto_slope_zero] at hs ⊢
    have ht : Tendsto (fun z ↦ u z + 1) (𝓝[≠] (0 : ℂ)) (𝓝 2) := by
      have hx := tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ)
        (hc.tendsto.add (tendsto_const_nhds (x := (1 : ℂ))))
      simpa only [hu,one_add_one_eq_two] using hx
    have h₂ : (2 : ℂ) ≠ 0 := by norm_num
    apply (hs.div ht h₂).congr'
    filter_upwards [ht.eventually_ne h₂] with z hz
    simp only [zero_add,hu,one_pow,smul_eq_mul]
    apply (div_eq_iff hz).mpr
    ring
  intro h
  have h' := h.mul h
  rw [hu,mul_one,one_mul,add_halves] at h'
  simp only [sq]
  exact h'

end BMSZ.Homogeneous
