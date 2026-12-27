import CombUnipotent.Analysis.TensorMap

/-!
# Continuous seminorms and the projective completion

Every continuous seminorm on the projective tensor is bounded on elementary
tensors by a single product of continuous seminorms. The bound includes all
finite suprema and does not require the given factors to be Hausdorff.
-/

noncomputable section
namespace BMSZ.Analysis
open UniformSpace Topology Filter
open scoped NNReal
variable {E F X : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup X] [Module ℂ X]

namespace Projective
variable [TopologicalSpace E] [TopologicalSpace F]

/-- Absorb a finite combination of projective seminorms into a product. -/
theorem product_bound {s : Seminorm ℂ (Projective E F)} (hs : Continuous s) :
    ∃ (p : Index E) (q : Index F), ∀ x y, s (elementary x y) ≤ p.val x * q.val y := by
  refine topology.induction_add_of_continuous (motive := fun s ↦
    ∃ (p : Index E) (q : Index F), ∀ x y, s (elementary x y) ≤ p.val x * q.val y)
    ?_ ?_ ?_ ?_ ?_ hs
  · exact fun i ↦ ⟨i.1,i.2,fun x y ↦ projective_tmul i.1.val i.2.val x y⟩
  · exact ⟨⟨0,continuous_const⟩,⟨0,continuous_const⟩,by simp⟩
  · rintro r s ⟨p,q,h⟩ ⟨u,v,k⟩
    refine ⟨⟨p.val+u.val,p.property.add u.property⟩,⟨q.val+v.val,q.property.add v.property⟩,
      fun x y ↦ ?_⟩
    simp only [add_apply]
    exact (add_le_add (h x y) (k x y)).trans (by
      nlinarith only [mul_nonneg (apply_nonneg p.val x) (apply_nonneg v.val y),
        mul_nonneg (apply_nonneg u.val x) (apply_nonneg q.val y)])
  · rintro r s hrs ⟨p,q,h⟩
    exact ⟨p,q,fun x y ↦ (hrs _).trans (h x y)⟩
  · rintro r C ⟨p,q,h⟩
    refine ⟨⟨C • p.val,continuous_const.mul p.property⟩,q,fun x y ↦ ?_⟩
    change (C : ℝ) * r (elementary x y) ≤ C * p.val x * q.val y
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h x y) C.val_nonneg

/-- In particular the restriction of a continuous seminorm on the completion
to the dense elementary tensors still admits one product bound. -/
theorem completed_product_bound {s : Seminorm ℂ (CompletedTensor E F)} (hs : Continuous s) :
    ∃ (p : Index E) (q : Index F), ∀ x y, s (pureTensor x y) ≤ p.val x * q.val y :=
  product_bound (s := s.comp Completion.toComplL.toLinearMap)
    (hs.comp (Completion.continuous_coe _))

end Projective

/-- The continuous seminorms of a polynormable space control continuity into
its completion. For a closed neighborhood it suffices to prove the inclusion
for the original points in a smaller open seminorm ball. -/
theorem continuous_into_completion [TopologicalSpace E] [IsTopologicalAddGroup E]
    [UniformSpace X] [IsUniformAddGroup X] [UniformContinuousConstSMul ℂ X]
    {ι : Type*} {p : SeminormFamily ℂ X ι} (hp : WithSeminorms p)
    (L : E →ₗ[ℂ] Completion X)
    (hc : ∀ (r : Seminorm ℂ X) (hr : Continuous r),
      Continuous ((completedGauge hr).comp L)) : Continuous L := by
  apply continuous_of_continuousAt_zero L
  rw [ContinuousAt,map_zero]
  intro A hA
  obtain ⟨U,hU,hu,hua⟩ := exists_mem_nhds_isClosed_subset hA
  have hco : (Completion.coe' : X → Completion X) ⁻¹' U ∈ 𝓝 0 :=
    (Completion.continuous_coe X).continuousAt (by simpa using hU)
  obtain ⟨⟨s,ε⟩,hε,hs⟩ := hp.hasBasis_zero_ball.mem_iff.mp hco
  have hr := hp.continuous_finsetSup_seminorm s
  have h (y : Completion X) : ε ≤ completedGauge hr y ∨ y ∈ U := by
    refine Completion.induction_on y
      ((isClosed_le continuous_const (continuous_completedGauge hr)).union hu) ?_
    intro x
    rw [completedGauge_coe]
    exact or_iff_not_imp_left.mpr (fun hx ↦ hs ((Seminorm.mem_ball_zero _).mpr (not_le.mp hx)))
  apply mem_of_superset (Seminorm.ball_mem_nhds (hc _ hr) hε)
  intro x hx
  have hk := (Seminorm.mem_ball_zero ((completedGauge hr).comp L)).mp hx
  exact hua ((h (L x)).resolve_left (not_le.mpr hk))

end BMSZ.Analysis
