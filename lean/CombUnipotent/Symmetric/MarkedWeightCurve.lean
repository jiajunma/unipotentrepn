import CombUnipotent.Symmetric.MarkedLogLift

/-! # Differentiation along arbitrary entrywise differentiable Cartan curves -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Filter Topology Det

variable {n : ℕ} {x : Marked n} {u : Bool} {w : Fin n → ℤ}

theorem expLog_derivative {y : ℝ → Fin n → ℂ} {v : Fin n → ℂ} (y₀ : y 0 = 1)
    (h : ∀ i, HasDerivAt (fun t ↦ y t i) (v i) 0) (w : Fin n → ℤ) :
    HasDerivAt (fun t ↦ expLog w (y t)) (∑ i, (w i : ℂ) / 2 * v i) 0 := by
  have hl (i : Fin n) : HasDerivAt (fun t ↦ Complex.log (y t i)) (v i) 0 := by
    have hi : y 0 i ∈ Complex.slitPlane := by
      rw [y₀, Pi.one_apply]
      exact Complex.one_mem_slitPlane
    simpa only [y₀, Pi.one_apply, div_one] using (h i).clog_real hi
  have hd : HasDerivAt (fun t ↦ ∑ i, (w i : ℂ) / 2 * Complex.log (y t i))
      (∑ i, (w i : ℂ) / 2 * v i) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ (hl i).const_mul _
  simpa [expLog, y₀] using hd.cexp

theorem weight_curve {G : Type*} [TopologicalSpace G] [One G]
    {χ : G → ℂ} {p : G → Fin n → ℂ} (hp : p 1 = 1)
    (h : χ =ᶠ[𝓝 1] fun g ↦ expLog w (p g))
    {c : ℝ → G} (h₀ : c 0 = 1) (hc : ContinuousAt c 0) {v : Fin n → ℂ}
    (hv : ∀ i, HasDerivAt (fun t ↦ p (c t) i) (v i) 0) :
    HasDerivAt (fun t ↦ χ (c t)) (∑ i, (w i : ℂ) / 2 * v i) 0 := by
  have ht : Tendsto c (𝓝 0) (𝓝 1) := h₀ ▸ hc.tendsto
  have he : (fun t ↦ p (c t)) 0 = 1 := (congrArg p h₀).trans hp
  exact (expLog_derivative he hv w).congr_of_eventuallyEq (ht.eventually h)

theorem HasWeight.curve {χ : x.torus u →* ℂ} (h : HasWeight χ w)
    {c : ℝ → x.torus u} (h₀ : c 0 = 1) (hc : ContinuousAt c 0) {v : Fin n → ℂ}
    (hv : ∀ i, HasDerivAt (fun t ↦ values (c t) i) (v i) 0) :
    HasDerivAt (fun t ↦ χ (c t)) (∑ i, (w i : ℂ) / 2 * v i) 0 :=
  weight_curve (values_one x u) h.local_formula h₀ hc hv

theorem Det.HasLiftWeight.curve {χ : x.detCover →* ℂ} (h : HasLiftWeight χ w)
    {c : ℝ → x.detCover} (h₀ : c 0 = 1) (hc : ContinuousAt c 0) {v : Fin n → ℂ}
    (hv : ∀ i, HasDerivAt (fun t ↦ values (project x (c t)) i) (v i) 0) :
    HasDerivAt (fun t ↦ χ (c t)) (∑ i, (w i : ℂ) / 2 * v i) 0 :=
  weight_curve (p := fun g ↦ values (project x g)) rfl h.local_formula h₀ hc hv

end BMSZ.Counting.Symmetric.Marked
