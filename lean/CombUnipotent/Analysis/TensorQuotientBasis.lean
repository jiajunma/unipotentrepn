import CombUnipotent.Analysis.TensorQuotientGauge

/-!
# A neighborhood basis on the projective tensor product

Unit balls of the projective seminorms obtained from two prescribed
seminorm bases already form a basis. In particular, first countability
passes to the tensor product and to its separated completion.
-/

noncomputable section
namespace BMSZ.Analysis.Projective
open Filter
open scoped Topology

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]

/-- Scale with a positive perturbation, allowing either seminorm to vanish. -/
theorem le_gauge_of_unit {p : Seminorm ℂ E} {q : Seminorm ℂ F}
    {s : Seminorm ℂ (Projective E F)}
    (h : ∀ x y, p x < 1 → q y < 1 → s (elementary x y) < 1) : s ≤ gauge p q := by
  apply le_gauge
  intro x y
  have ht : Tendsto (fun ε : ℝ ↦ (p x + ε) * (q y + ε)) (𝓝[>] 0) (𝓝 (p x * q y)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using (show Continuous (fun ε : ℝ ↦ (p x + ε) * (q y + ε)) by fun_prop).tendsto 0
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  let a := p x + ε
  let b := q y + ε
  have ha : 0 < a := add_pos_of_nonneg_of_pos (apply_nonneg _ _) hε
  have hb : 0 < b := add_pos_of_nonneg_of_pos (apply_nonneg _ _) hε
  have hx : p ((a : ℂ)⁻¹ • x) < 1 := by
    rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ha.le,inv_mul_lt_one₀ ha]
    exact lt_add_of_pos_right _ hε
  have hy : q ((b : ℂ)⁻¹ • y) < 1 := by
    rw [map_smul_eq_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hb.le,inv_mul_lt_one₀ hb]
    exact lt_add_of_pos_right _ hε
  have hh := h _ _ hx hy
  rw [map_smul elementary,LinearMap.smul_apply,map_smul (elementary x),map_smul_eq_mul,map_smul_eq_mul,
    norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg hb.le,inv_mul_lt_one₀ ha,inv_mul_lt_iff₀' hb] at hh
  exact hh.le

variable [TopologicalSpace E] [TopologicalSpace F]
  [IsTopologicalAddGroup E] [IsTopologicalAddGroup F]

theorem hasBasis_gauge {I J : Type*} {p : I → Seminorm ℂ E} {q : J → Seminorm ℂ F}
    (hp : (𝓝 (0 : E)).HasBasis (fun _ : I ↦ True) (fun i ↦ (p i).ball 0 1))
    (hq : (𝓝 (0 : F)).HasBasis (fun _ : J ↦ True) (fun j ↦ (q j).ball 0 1))
    (hcp : ∀ i, Continuous (p i)) (hcq : ∀ j, Continuous (q j)) :
    (𝓝 (0 : Projective E F)).HasBasis (fun _ : I × J ↦ True)
      (fun z ↦ (gauge (p z.1) (q z.2)).ball 0 1) := by
  have : PolynormableSpace ℂ (Projective E F) := topology.toPolynormableSpace
  apply (PolynormableSpace.hasBasis_zero_ball ℂ (Projective E F)).to_hasBasis
  · intro s hs
    have he : Continuous (fun z : E × F ↦ s (elementary z.1 z.2)) :=
      hs.comp continuous_elementary
    have h : {z : E × F | s (elementary z.1 z.2) < 1} ∈ 𝓝 (0,0) :=
      (he.continuousAt (x := (0,0))).preimage_mem_nhds
        (gt_mem_nhds (show s (elementary 0 0) < (1 : ℝ) by simp))
    obtain ⟨⟨i,j⟩,_,hh⟩ := (hp.prod_nhds hq).mem_iff.mp h
    have hle : s ≤ gauge (p i) (q j) := le_gauge_of_unit fun x y hx hy ↦
      hh (a := (x,y)) ⟨(p i).mem_ball_zero.mpr hx,(q j).mem_ball_zero.mpr hy⟩
    refine ⟨(i,j),trivial,fun z hz ↦ s.mem_ball_zero.mpr ?_⟩
    exact (hle z).trans_lt ((gauge (p i) (q j)).mem_ball_zero.mp hz)
  · rintro ⟨i,j⟩ _
    exact ⟨_,continuous_projective (hcp i) (hcq j),Set.Subset.rfl⟩

variable [PolynormableSpace ℂ E] [PolynormableSpace ℂ F]

omit [IsTopologicalAddGroup E] in
theorem index_basis :
    (𝓝 (0 : E)).HasBasis (fun _ : Index E ↦ True) (fun i ↦ i.val.ball 0 1) :=
  (PolynormableSpace.hasBasis_zero_ball ℂ E).to_hasBasis
    (fun p hp ↦ ⟨⟨p,hp⟩,trivial,Set.Subset.rfl⟩)
    (fun i _ ↦ ⟨i.val,i.prop,Set.Subset.rfl⟩)

theorem first_countable [FirstCountableTopology E] [FirstCountableTopology F] :
    FirstCountableTopology (Projective E F) := by
  obtain ⟨p,hp,hbp⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ E).exists_antitone_subbasis
  obtain ⟨q,hq,hbq⟩ := (PolynormableSpace.hasBasis_zero_ball ℂ F).exists_antitone_subbasis
  have : (𝓝 (0 : Projective E F)).IsCountablyGenerated :=
    (hasBasis_gauge hbp.toHasBasis hbq.toHasBasis hp hq).isCountablyGenerated
  have : (uniformity (Projective E F)).IsCountablyGenerated :=
    IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.firstCountableTopology _

end BMSZ.Analysis.Projective
