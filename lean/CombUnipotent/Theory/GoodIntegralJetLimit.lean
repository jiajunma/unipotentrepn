import CombUnipotent.Theory.GoodIntegralPlaneCharts

/-! # Closed graph for an operator detected by pointwise scalar differences -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open Filter Topology
open scoped Classical

namespace Directional

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [UniformSpace W] [IsUniformAddGroup W]
  [PolynormableSpace ℂ W] [FirstCountableTopology W] [CompleteSpace W]

theorem scalar_limit (f : ℕ → W →L[ℂ] ℂ) (L : W →ₗ[ℂ] ℂ)
    (h : ∀ w, Tendsto (fun n ↦ f n w) atTop (𝓝 (L w))) : Continuous L := by
  have := frechet_baire W
  let p := fun n ↦ (normSeminorm ℂ ℂ).comp (f n).toLinearMap
  have hb : BddAbove (Set.range p) := by
    rw [Seminorm.bddAbove_range_iff]
    exact fun w ↦ (h w).norm.bddAbove_range
  have hc : Continuous (⨆ n, p n : Seminorm ℂ W) := by
    rw [Seminorm.coe_iSup_eq hb]
    exact Seminorm.continuous_iSup p (fun n ↦ (f n).continuous.norm) hb
  have hL : Continuous ((normSeminorm ℂ ℂ).comp L) := by
    apply Seminorm.continuous_of_le hc
    intro w
    exact le_of_tendsto (h w).norm (Eventually.of_forall fun n ↦ (le_ciSup hb n) w)
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero,tendsto_zero_iff_norm_tendsto_zero]
  exact hL.tendsto' _ _ (show ‖L 0‖ = 0 by simp)

theorem operator_limit {I : Type*} (e : I → W →L[ℂ] ℂ)
    (he : ∀ x y, (∀ i, e i x = e i y) → x = y) (f : ℕ → W →L[ℂ] W)
    (h : ∀ w, ∃ v, ∀ i, Tendsto (fun n ↦ e i (f n w)) atTop (𝓝 (e i v))) :
    ∃ T : W →L[ℂ] W, ∀ w i, Tendsto (fun n ↦ e i (f n w)) atTop (𝓝 (e i (T w))) := by
  choose a ha using h
  let T : W →ₗ[ℂ] W :=
    { toFun := a
      map_add' u v := he _ _ fun i ↦ tendsto_nhds_unique (ha (u+v) i)
        (by simpa only [map_add] using (ha u i).add (ha v i))
      map_smul' c u := he _ _ fun i ↦ tendsto_nhds_unique (ha (c • u) i)
        (by simpa only [map_smul,RingHom.id_apply] using (ha u i).const_smul c) }
  have := frechet_baire W
  have hc : Continuous T := by
    refine QuotientDual.continuous_of_graph T ?_
    intro x y z hx hy
    apply he
    intro i
    have hs := scalar_limit (fun n ↦ (e i).comp (f n)) ((e i).toLinearMap.comp T)
      (fun w ↦ ha w i)
    exact tendsto_nhds_unique ((hs.tendsto x).comp hx) (((e i).continuous.tendsto _).comp hy)
  exact ⟨⟨T,hc⟩,ha⟩

end Directional

end BMSZ.Theory.GoodIntegral
