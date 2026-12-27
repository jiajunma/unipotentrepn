import CombUnipotent.Analysis.QuotientDualCategory

/-! # Recognition of the full smooth contragredient -/

noncomputable section
namespace BMSZ.Analysis.QuotientDual
open Filter Topology MeasureTheory

variable {H V U W : Type*} [Group H] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  {π : H → V →L[ℂ] V} {σ : H → U →L[ℂ] U} {ρ : H → W →L[ℂ] W}
  {B : Pairing V U} {C : Pairing V W}

theorem first_quotient [IsTopologicalAddGroup U] [FirstCountableTopology U]
    (N : Submodule ℂ U) : FirstCountableTopology (U ⧸ N) := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := N.mkQ_surjective y
  rw [← N.isOpenMap_mkQ.map_nhds_eq N.isQuotientMap_mkQ.continuous.continuousAt]
  infer_instance

/-- Separate hypothesis on the category of representations. -/
def ClosedImages (σ : H → U →L[ℂ] U) (ρ : H → W →L[ℂ] W) : Prop :=
  ∀ j : U →L[ℂ] W, (∀ g u, j (σ g u) = ρ g (j u)) → IsClosed (Set.range j)

section
variable [MeasurableSpace H] {μ : Measure H} {test : Set (H → ℂ)}

/-- For an inversion-invariant measure the second factorization can be
expressed in the usual convention by inverting the test functions. -/
theorem inverse_factor [MeasurableInv H] [μ.IsInvInvariant]
    (ht : ∀ f ∈ test, (fun g ↦ f g⁻¹) ∈ test)
    (hd : OpenCell.Factorization μ test (fun g ↦ σ g)) :
    OpenCell.Factorization μ test (fun g ↦ σ g⁻¹) := by
  intro u
  obtain ⟨n,f,v,hf,hu⟩ := hd u
  refine ⟨n,fun i g ↦ f i g⁻¹,v,fun i ↦ ht _ (hf i),fun L ↦ ?_⟩
  rw [hu]
  exact Finset.sum_congr rfl fun i _ ↦
    (integral_inv_eq_self (fun g ↦ f i g * L (σ g (v i))) μ).symm

end

section
variable [IsTopologicalAddGroup U] [ContinuousSMul ℂ U] [FirstCountableTopology U]
  [IsTopologicalAddGroup W] [ContinuousSMul ℂ W] [FirstCountableTopology W]

omit [ContinuousSMul ℂ U] [Module ℂ U] in
theorem baire_of_complete
    (hu : @CompleteSpace U (IsTopologicalAddGroup.rightUniformSpace _)) :
    BaireSpace U := by
  let : UniformSpace U := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup U := isUniformAddGroup_of_addCommGroup
  let : (uniformity U).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let : PseudoMetricSpace U := UniformSpace.pseudoMetricSpace U
  infer_instance

theorem Paired.continuous_map (b : Paired π σ B) (c : Paired π ρ C)
    (hu : @CompleteSpace U (IsTopologicalAddGroup.rightUniformSpace _))
    (hw : @CompleteSpace W (IsTopologicalAddGroup.rightUniformSpace _))
    (j : U →ₗ[ℂ] W) (hj : ∀ x u, C x (j u) = B x u) : Continuous j := by
  have := baire_of_complete hu
  let : UniformSpace W := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup W := isUniformAddGroup_of_addCommGroup
  apply continuous_of_graph j
  intro u w z hz hy
  apply c.ext
  intro x
  have h₁ : Tendsto (fun n ↦ B x (z n)) atTop (𝓝 (B x u)) :=
    (b.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hz
  have h₂ : Tendsto (fun n ↦ C x (j (z n))) atTop (𝓝 (C x w)) :=
    (c.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.tendsto.comp hy
  simp_rw [hj] at h₂
  exact (hj x u).trans (tendsto_nhds_unique h₁ h₂)

/-- No smoothing or duality theorem for the candidate right quotient is needed. -/
theorem Paired.identify [Module ℝ W] [IsScalarTower ℝ ℂ W] [LocallyConvexSpace ℝ W]
    [MeasurableSpace H] {μ : Measure H} {test : Set (H → ℂ)}
    (b : Paired π σ B) (c : Paired π ρ C)
    (hu : @CompleteSpace U (IsTopologicalAddGroup.rightUniformSpace _))
    (hw : @CompleteSpace W (IsTopologicalAddGroup.rightUniformSpace _))
    (hd : OpenCell.Factorization μ test (fun g ↦ σ g))
    (hs : OpenCell.Smoothing μ test (fun g ↦ π g) C.flip)
    (hd' : OpenCell.Factorization μ test (fun g ↦ ρ g⁻¹))
    (hs' : OpenCell.Smoothing μ test (fun g ↦ ρ g) C)
    (hc : ClosedImages σ ρ) :
    ∃ e : U ≃L[ℂ] W, (∀ x u, C x (e u) = B x u) ∧
      (∀ g u, e (σ g u) = ρ g (e u)) ∧ ∀ w, ∃! u, ∀ x, B x u = C x w := by
  obtain ⟨j,hj⟩ := b.compare c hd hs
  have hjc := b.continuous_map c hu hw j hj
  have hje := b.equivariant c j hj
  have hcl : IsClosed (Set.range j) := hc ⟨j,hjc⟩ hje
  have hr := (b.dense c hd' hs' j hj).closure_range
  rw [hcl.closure_eq] at hr
  have hsur (w : W) : ∃ u, j u = w := by
    change w ∈ Set.range j
    rw [hr]
    trivial
  let e := LinearEquiv.ofBijective j ⟨b.injective j hj,hsur⟩
  have hi (x w) : B x (e.symm w) = C x w := by
    rw [← hj]
    exact congrArg (C x) (e.apply_symm_apply w)
  have hc' := c.continuous_map b hw hu e.symm.toLinearMap hi
  refine ⟨⟨e,hjc,hc'⟩,hj,hje,fun w ↦ ⟨e.symm w,fun x ↦ hi x w,?_⟩⟩
  intro u he
  exact b.ext (fun x ↦ (he x).trans (hi x w).symm)

end
end BMSZ.Analysis.QuotientDual
