import CombUnipotent.Howe.TaylorMoments

/-! # Uniform Taylor errors for signed kernels with prescribed moments -/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis.OpenCell.Frechet MeasureTheory Filter Topology
open scoped SchwartzMap

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  {n : ℕ} (c : Coordinates G B n)
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E}
  (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ j, Generates π (c.d j) (D j))

include hd in
theorem kernel_estimate (a : Cofinal π) (q : Controlled π) (m : ℕ) :
    ∃ p : Seminorm ℂ E, Continuous p ∧
      ∀ b : ℝ, 0 < b → ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ φ : 𝓢(Box n, ℂ), (∀ x, φ x ≠ 0 → ‖x‖ ≤ b) → Taylor.Moments φ (m+1) →
      ∀ v, q.p (v - (Window.unit c).smear hs h φ v) ≤
        (∫ x, ‖φ x‖) * (p v * (h*b)^(m+1)) := by
  obtain ⟨p,hp,hp'⟩ := Taylor.word_remainder a c.d D (fun j ↦ c.dir (axis j)) hd q (m+1)
  refine ⟨p,hp,fun b hb ↦ ?_⟩
  filter_upwards [shrink_ball c hb,self_mem_nhdsWithin] with h hh hpos φ hφ hm v
  have ht : 0 < h := hpos
  let u := Window.unit c
  obtain ⟨L,hL,he⟩ := norming q.cont (v - u.smear hs h φ v)
  obtain ⟨hi,hi'⟩ := u.applied hs h φ v L
  obtain ⟨hj,hj'⟩ := Taylor.cancellation D v L h (Taylor.support_bound hφ) hm
  rw [← he,map_sub,← hj',hi',← integral_sub hj hi,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((φ.integrable).norm.mul_const _) (.of_forall fun x ↦ ?_)
  by_cases hx : φ x = 0
  · simp [Window.density,hx]
  obtain ⟨h₁,h₂⟩ := hh x (hφ x hx)
  rw [Window.density,h₁,one_mul,← mul_sub,norm_mul,norm_sub_rev,← map_sub]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ((hL _).trans (hp' _ v h₂)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (apply_nonneg _ _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (hφ x hx) ht.le

end BMSZ.Howe.Scale
