import CombUnipotent.Analysis.OpenCellGeometryKernelTests

/-! # Weak smoothness and continuity of the section operators -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open ContDiff Filter Topology

theorem Kernel.weak_smooth_continuous {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [PolynormableSpace ℂ E] {f : V → E}
    (h : ∀ L : E →L[ℂ] ℂ, ContDiff ℝ ∞ (L ∘ f)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let S := Metric.closedBall x 1
  let u := fun y : S ↦ (dist (y : V) x : ℂ)⁻¹ • (f y - f x)
  have h₀ (L : E →L[ℂ] ℂ) : ∃ C : ℝ, ∀ y, ‖L (u y)‖ ≤ C := by
    obtain ⟨C,hC⟩ := (h L).contDiffOn.exists_lipschitzOnWith (by simp)
      (convex_closedBall x 1) (isCompact_closedBall _ _)
    refine ⟨C,fun y ↦ ?_⟩
    change ‖L ((dist (y : V) x : ℂ)⁻¹ • (f y - f x))‖ ≤ _
    rw [map_smul,map_sub,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg dist_nonneg,
      ← dist_eq_norm]
    by_cases hy : (y : V) = x
    · simp [hy]
    rw [inv_mul_le_iff₀ (dist_pos.mpr hy),mul_comm]
    exact hC.dist_le_mul _ y.property _ (Metric.mem_closedBall_self zero_le_one)
  apply ((PolynormableSpace.withSeminorms ℂ E).tendsto_nhds _ _).mpr
  rintro ⟨p,hp⟩ ε hε
  obtain ⟨C,hC⟩ := Kernel.weak_bound u h₀ p hp
  have hε' : ∀ᶠ y in 𝓝 x, dist y x * C < ε :=
    ((continuous_id.dist continuous_const).mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε : dist x x * C < ε))
  filter_upwards [Metric.closedBall_mem_nhds x one_pos,hε'] with y hy he
  by_cases hxy : y = x
  · simp [hxy,hε]
  have ht := hC ⟨y,hy⟩
  change p ((dist y x : ℂ)⁻¹ • (f y - f x)) ≤ C at ht
  rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg dist_nonneg,
    inv_mul_le_iff₀ (dist_pos.mpr hxy)] at ht
  exact ht.trans_lt he

namespace Induction

variable {G H Y E F W : Type*} [Group G] [Group H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  {χ : G →* ℂ} {ρ : G → E →L[ℂ] E} {M : Model H Y F W χ ρ}

variable [FirstCountableTopology F] [CompleteSpace F] [ContinuousSMul ℂ F]
  [FirstCountableTopology W] [CompleteSpace W] [ContinuousSMul ℂ W] [T2Space E]

/-- Scalar evaluations suffice to exchange elementary sections with strong
right derivatives, before constructing the tensor extension. -/
theorem Model.continuous_elementary (ev : Y → F →L[ℂ] ℂ)
    (hv : ∀ y f, ev y f = M.value f y) (x : E) : Continuous (M.elementary x) := by
  have := frechet_baire F
  apply QuotientDual.continuous_of_graph
  intro f w s hs hw
  apply M.fib.separate
  intro y
  have h₀ := ((M.fib.ev y).continuous.tendsto _).comp hw
  have h₁ := (((ev y).continuous.tendsto _).comp hs).smul_const x
  simp only [Function.comp_def,M.pure] at h₀
  simp only [Function.comp_def,hv] at h₁
  rw [M.pure]
  exact tendsto_nhds_unique h₁ h₀

end Induction
end BMSZ.Analysis.OpenCell
