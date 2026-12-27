import CombUnipotent.Analysis.OpenCellCompactLine

/-! # Differentiation along one compact one-parameter subgroup -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace
open Closure
variable {K E Q : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [IsTopologicalGroup K]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E] [FirstCountableTopology E]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {σ : K →* (E →L[ℂ] E)} {τ : ℂ →+* ℂ} {j : E →SL[τ] C(K,Q)}
  {P : Set (ℝ → K)}

/-- A real one-parameter subgroup used by the compact coordinate chart. -/
structure Direction (p : ℝ → K) : Prop where
  cont : Continuous p
  zero : p 0 = 1
  add : ∀ s t, p (s+t) = p s * p t

omit [CompactSpace K] [IsTopologicalGroup K] [PolynormableSpace ℂ E] [T2Space E]
  [CompleteSpace E] [FirstCountableTopology E] in
theorem direction_derivative {p : ℝ → K} {T : E →L[ℂ] E}
    (hp : Direction p) (hσ : Weak (σ ∘ p))
    (hd : ∀ x, Tendsto (delta (fun t ↦ σ (p t) x)) atTop (𝓝 (T x)))
    (u : E) (L : E →L[ℂ] ℂ) (t) :
    HasDerivAt (fun s ↦ L (σ (p s) u)) (L (σ (p t) (T u))) t := by
  have h := ((hσ u L).differentiable (by simp) t).hasDerivAt
  have ht : Tendsto Closure.step atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨step_lim,Eventually.of_forall fun n ↦ (step_pos n).ne'⟩
  have he : deriv (fun s ↦ L (σ (p s) u)) t = L (σ (p t) (T u)) := by
    apply tendsto_nhds_unique (h.tendsto_slope_zero.comp ht)
    have eq (s : ℝ) : σ (p (t+s)) u = σ (p t) (σ (p s) u) := by
      rw [hp.add,map_mul]; rfl
    have e₀ : σ (p 0) u = u := by rw [hp.zero,map_one]; rfl
    simpa only [Function.comp_def,eq,e₀,delta,map_smul,map_sub,smul_eq_mul,
      Complex.real_smul,Complex.ofReal_inv] using
      ((L.continuous.comp (σ (p t)).continuous).tendsto _).comp (hd u)
  rw [← he]
  exact h

end Compact
end BMSZ.Analysis.OpenCell
