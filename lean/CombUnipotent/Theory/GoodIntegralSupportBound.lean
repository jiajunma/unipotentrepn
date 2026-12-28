import CombUnipotent.Theory.GoodIntegralSupportParameter

/-! # From locally uniform compact support to the uniform norm -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Filter Topology Metric BoundedContinuousFunction
open scoped Classical ContDiff

namespace Directional.Schwartz

variable {X P Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → P → Y}

theorem Parameter.represent (hf : Parameter f) (hs : UniformSupport f) :
    ∃ T : X → P →ᵇ Y, ∀ x p, T x p = f x p := by
  have one (x : X) : ∃ t : P →ᵇ Y, ∀ p, t p = f x p := by
    have hc : Continuous (f x) := hf.joint.comp (continuous_const.prodMk continuous_id)
    obtain ⟨S,hS,h⟩ := hs x
    obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨ofNormedAddCommGroup _ hc (max C 0) (fun p ↦ ?_),fun _ ↦ rfl⟩
    by_cases hp : p ∈ S
    · exact (hC _ hp).trans (le_max_left _ _)
    · rw [h.self_of_nhds _ hp,norm_zero]
      exact le_max_right _ _
  exact Classical.skolem.mp one

theorem Parameter.continuous (hf : Parameter f) (hs : UniformSupport f)
    {T : X → P →ᵇ Y} (hT : ∀ x p, T x p = f x p) : Continuous T := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨S,hS,h⟩ := hs x
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let F : C(X × S,Y) := ⟨fun z ↦ f z.1 z.2,
    hf.joint.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  filter_upwards [h,Metric.continuousAt_iff'.mp (F.curry.continuous.continuousAt
    (x := x)) ε hε] with y hy hd
  suffices dist (T y) (T x) ≤ dist (F.curry y) (F.curry x) from this.trans_lt hd
  refine (BoundedContinuousFunction.dist_le dist_nonneg).mpr fun p ↦ ?_
  rw [hT,hT]
  by_cases hp : p ∈ S
  · exact ContinuousMap.dist_apply_le_dist (f := F.curry y) (g := F.curry x) ⟨p,hp⟩
  · rw [hy _ hp,h.self_of_nhds _ hp,dist_self]
    exact dist_nonneg

/-- Move one differentiable argument outside the uniform norm. -/
theorem flip_parameter :
    ∃ L : (P →ᵇ X →L[ℝ] Y) →L[ℝ] X →L[ℝ] P →ᵇ Y, ∀ F x p, L F x p = F p x := by
  let v (F : P →ᵇ X →L[ℝ] Y) (x : X) : P →ᵇ Y :=
    (ContinuousLinearMap.apply ℝ Y x).compLeftContinuousBounded P F
  have hv (F x) : ‖v F x‖ ≤ ‖F‖ * ‖x‖ := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
    intro p
    exact ((F p).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (F.norm_coe_le_norm p) (norm_nonneg _))
  let t (F : P →ᵇ X →L[ℝ] Y) : X →ₗ[ℝ] P →ᵇ Y := {
    toFun := v F
    map_add' := fun x y ↦ BoundedContinuousFunction.ext fun p ↦ (F p).map_add x y
    map_smul' := fun c x ↦ BoundedContinuousFunction.ext fun p ↦ (F p).map_smul c x }
  let L : (P →ᵇ X →L[ℝ] Y) →ₗ[ℝ] X →L[ℝ] P →ᵇ Y := {
    toFun := fun F ↦ (t F).mkContinuous ‖F‖ (hv F)
    map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
      BoundedContinuousFunction.ext fun _ ↦ rfl
    map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦
      BoundedContinuousFunction.ext fun _ ↦ rfl }
  have hb (F) : ‖L F‖ ≤ 1 * ‖F‖ := by
    rw [one_mul]
    exact (L F).opNorm_le_bound (norm_nonneg F) (hv F)
  let L' := LinearMap.mkContinuous (E := P →ᵇ X →L[ℝ] Y) (F := X →L[ℝ] P →ᵇ Y)
    (σ := RingHom.id ℝ) L 1 hb
  exact ⟨L',fun _ _ _ ↦ rfl⟩

end Directional.Schwartz

end BMSZ.Theory.GoodIntegral
