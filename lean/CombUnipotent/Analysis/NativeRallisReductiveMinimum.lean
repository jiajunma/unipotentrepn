import CombUnipotent.Analysis.NativeRallisReductivePaths
import CombUnipotent.Analysis.NativeRallisReductiveStationary
import CombUnipotent.Analysis.NativeRallisReductiveAdjoint

/-! # Contraction of the common zeros of the trace symbols -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open LinearMap Metric NormedSpace BMSZ.Howe.Scale
open scoped Classical RealInnerProductSpace

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {c : Frame V n} (M : Model G R c)

theorem contract_nilpotent {X : c.lie} (hx : IsNilpotent X.val)
    {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [ContinuousSMul ℝ W] (F : c.lie →ₗ[ℝ] W) :
    (0 : W) ∈ closure (F '' M.realOrbit X) := by
  let _ : NormedAddCommGroup c.lie := c.realCore.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ c.lie := InnerProductSpace.ofCore c.realCore.toCore
  have := FiniteDimensional.proper ℝ c.lie
  have hne : (M.realOrbit X).Nonempty := ⟨_,1,rfl⟩
  obtain ⟨Y,hY,hmin⟩ := isClosed_closure.exists_infDist_eq_dist hne.closure 0
  have hm (g : G) : ‖Y‖ ≤ ‖M.realAd g Y‖ := by
    have ht := infDist_le_dist_of_mem (x := 0) (M.closure_adjoint hY g)
    rwa [hmin,dist_zero_left,dist_zero_left] at ht
  have he : Y = 0 := by
    apply stationary_zero c Y (M.closure_nilpotent hx hY)
    intro H
    let f (t : ℝ) := M.realAd (M.path H t) Y
    have h0 : f 0 = Y := by
      unfold f
      rw [(M.path_direction H).zero,M.ad_one]
    have hh : IsLocalMin (fun t ↦ ‖f t‖^2) 0 := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      change ‖f 0‖^2 ≤ ‖f t‖^2
      rw [h0]
      exact pow_le_pow_left₀ (norm_nonneg _) (hm _) _
    have hd : HasDerivAt f (c.bracketReal H Y) 0 := M.real_variation LinearMap.id H Y
    have hz := hh.hasDerivAt_eq_zero hd.norm_sq
    rw [h0] at hz
    exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
  have h := mem_closure_image F.continuous_of_finiteDimensional.continuousAt hY
  rwa [he,map_zero] at h

theorem contract_small {ξ : Box n} {z : ℂ} (hz : z ≠ 0)
    (h : ∀ m : ℕ, 0 < m → m ≤ Module.finrank ℂ V → c.symbol ξ z m = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : G, ∀ i : Fin n, ‖∑ j, ξ j * M.chart.adjoint g (axis i) j‖ < ε := by
  let F : c.lie →ₗ[ℝ] Box n :=
    LinearMap.pi fun i ↦ (realTrace c.lie).flip (c.a i)
  have hn := (c.common_zeros ξ hz).mp h
  obtain ⟨_,⟨_,⟨g,rfl⟩,rfl⟩,hg⟩ := Metric.mem_closure_iff.mp
    (contract_nilpotent M hn F) ε hε
  rw [dist_zero_left] at hg
  refine ⟨g⁻¹,fun i ↦ ?_⟩
  have he : F (M.realAd g (c.raised ξ)) i = ∑ j, ξ j * M.chart.adjoint g⁻¹ (axis i) j := by
    change realTrace c.lie _ _ = _
    rw [realTrace_symm,M.trace_adjoint,c.raised_pair]
    change ∑ j, ξ j * c.a.equivFun (M.realAd g⁻¹ (c.a i)) j = _
    rw [M.coordinates_ad,Model.basis_vector]
  rw [← he]
  exact (norm_le_pi_norm _ _).trans_lt hg

end BMSZ.Analysis.OpenCell.Reductive
