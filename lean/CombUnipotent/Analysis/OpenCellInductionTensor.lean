import CombUnipotent.Analysis.OpenCellInduction

/-!
# Extending pure section maps to the completed tensor product

Continuity of the elementary section map controls each target seminorm.
A translated seminorm estimate then extends with its original integrable
factor, uniformly over the completed tensor product.
-/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Induction
open MeasureTheory UniformSpace
open scoped Topology

variable {E F W G : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
  [AddCommGroup W] [Module ℂ W] [UniformSpace W]
  [IsUniformAddGroup W] [PolynormableSpace ℂ W]
  [CompleteSpace W] [T2Space W] [UniformContinuousConstSMul ℂ W]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F]

/-- Continuous bilinear maps into the smooth section space extend uniquely
to completed projective tensors. -/
theorem extend (M : E →ₗ[ℂ] F →ₗ[ℂ] W)
    (hc : Continuous (fun z : E × F ↦ M z.1 z.2)) :
    ∃ L : CompletedTensor E F →L[ℂ] W, ∀ x y, L (pureTensor x y) = M x y := by
  let D : Projective E F →ₗ[ℂ] W := TensorProduct.lift M
  have hD : Continuous D := by
    apply (PolynormableSpace.withSeminorms ℂ W).continuous_of_continuous_comp
    rintro ⟨s,hs⟩
    have h : {z : E × F | s (M z.1 z.2) < 1} ∈ 𝓝 (0,0) :=
      ((hs.comp hc).continuousAt (x := (0,0))).preimage_mem_nhds
        (gt_mem_nhds (show s (M 0 0) < (1 : ℝ) by simp))
    obtain ⟨⟨p,q⟩,⟨hp,hq⟩,hh⟩ :=
      ((PolynormableSpace.hasBasis_zero_ball ℂ E).prod_nhds
        (PolynormableSpace.hasBasis_zero_ball ℂ F)).mem_iff.mp h
    exact Seminorm.continuous_of_le (Projective.continuous_projective hp hq)
      (Projective.le_gauge_of_unit fun x y hx hy ↦
        hh (a := (x,y)) ⟨p.mem_ball_zero.mpr hx,q.mem_ball_zero.mpr hy⟩)
  let D' : Projective E F →L[ℂ] W := ⟨D,hD⟩
  exact ⟨D'.fromCompletion,fun x y ↦ D'.fromCompletion_apply_coe (Projective.elementary x y)⟩

variable [MeasurableSpace G] {μ : Measure G} {T : G → CompletedTensor E F →L[ℂ] W}

omit [PolynormableSpace ℂ E] [PolynormableSpace ℂ F] [CompleteSpace W] [T2Space W]
  [UniformContinuousConstSMul ℂ W] [PolynormableSpace ℂ W] [IsUniformAddGroup W] in
theorem control_of_pure (hm : ∀ z, StronglyMeasurable fun g ↦ T g z)
    (hb : ∀ r : Seminorm ℂ W, Continuous r →
      ∃ (a : G → ℝ) (p : Seminorm ℂ E) (q : Seminorm ℂ F),
        Integrable a μ ∧ Continuous p ∧ Continuous q ∧ (∀ g, 0 ≤ a g) ∧
        ∀ g x y, r (T g (pureTensor x y)) ≤ a g * (p x * q y)) :
    Control μ T := by
  refine ⟨hm,fun r hr ↦ ?_⟩
  obtain ⟨a,p,q,ha,hp,hq,hpos,h⟩ := hb r hr
  refine ⟨a,tensorGauge hp hq,ha,continuous_tensorGauge hp hq,hpos,fun g z ↦ ?_⟩
  refine Completion.induction_on z (isClosed_le (hr.comp (T g).continuous)
    (continuous_const.mul (continuous_tensorGauge hp hq))) ?_
  intro u
  let A := (T g).comp (Completion.toComplL : Projective E F →L[ℂ] CompletedTensor E F)
  have he : tensorGauge hp hq (u : CompletedTensor E F) = Projective.gauge p q u :=
    completedGauge_coe _ u
  rw [he]
  exact (tensorGenerators p q).bound (r.comp A.toLinearMap) (hpos g)
    (fun z ↦ h g z.1 z.2) u

end BMSZ.Analysis.OpenCell.Induction
