import CombUnipotent.Analysis.OpenCellCompactDirection

/-! # Endpoint estimates for a compact orbit, including the conjugate dual -/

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

omit [CompactSpace K] [IsTopologicalGroup K] [PolynormableSpace ℂ E] [T2Space E]
  [CompleteSpace E] [FirstCountableTopology E] in
theorem real_direction {p : ℝ → K} {T : E →L[ℂ] E}
    (hp : Direction p) (hσ : Weak (σ ∘ p))
    (hd : ∀ x, Tendsto (delta (fun t ↦ σ (p t) x)) atTop (𝓝 (T x)))
    (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    (u : E) (L : E →SL[τ] ℂ) (t) :
    HasDerivAt (fun s ↦ L (σ (p s) u)) (L (σ (p t) (T u))) t := by
  rcases hτ with rfl|rfl
  · exact direction_derivative hp hσ hd u L t
  · let P : E →L[ℂ] ℂ := {
      toFun x := star (L x)
      map_add' := by intros; simp
      map_smul' := by intros; simp [map_smulₛₗ]
      cont := L.continuous.star }
    have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (direction_derivative hp hσ hd u P t)
    simpa [Function.comp_def,P] using h

omit [CompactSpace K] [PolynormableSpace ℂ E] [T2Space E] [CompleteSpace E]
  [FirstCountableTopology E] in
theorem line {p : ℝ → K} {T : E →L[ℂ] E}
    (hp : Direction p) (hσ : Weak (σ ∘ p))
    (hd : ∀ x, Tendsto (delta (fun t ↦ σ (p t) x)) atTop (𝓝 (T x)))
    (hτ : τ = RingHom.id ℂ ∨ τ = starRingEnd ℂ)
    (he : ∀ k x y, j (σ k y) x = j y (x*k)) (u : E) (x : K) :
    ‖j u x‖ ^ 2 ≤ ∫ t in (0:ℝ)..1, 2 * ‖j u (x * p t)‖ ^ 2 + ‖j (T u) (x * p t)‖ ^ 2 := by
  let f (y : E) (t : ℝ) := j y (x*p t)
  have hc (y) : Continuous (f y) := (j y).continuous.comp (continuous_const.mul hp.cont)
  have e : f u 0 = j u x := by simp [f,hp.zero]
  rw [← e]
  apply endpoint_vector (hc u) (hc (T u))
  intro t
  let L : E →SL[τ] ℂ := (innerSL ℂ (f u 0)).comp ((ContinuousMap.evalCLM ℂ x).comp j)
  have h := real_direction hp hσ hd hτ u L t
  change HasDerivAt (fun s ↦ ⟪f u 0,j (σ (p s) u) x⟫_ℂ)
    ⟪f u 0,j (σ (p t) (T u)) x⟫_ℂ t at h
  simp only [he] at h
  exact h

end Compact
end BMSZ.Analysis.OpenCell
