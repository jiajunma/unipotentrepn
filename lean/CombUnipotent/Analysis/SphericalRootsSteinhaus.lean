import CombUnipotent.Analysis.SphericalRootsUnimodular

/-! # Haar-null zero sets of finite-dimensional coefficients -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots
open MeasureTheory Filter Topology Set
open scoped Pointwise

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (dg : Measure G) [dg.IsHaarMeasure]

theorem overlap {E : Set G} (he : IsCompact E) (hp : 0 < dg E) :
    ∀ᶠ u : G in 𝓝 1, 0 < dg (E ∩ (u * ·) ⁻¹' E) := by
  filter_upwards [eventually_nhds_one_measure_smul_sdiff_lt he he.isClosed hp.ne' (μ := dg)]
    with u hu
  have hh := measure_inter_add_sdiff (μ := dg) (u • E) he.measurableSet
  rw [measure_smul] at hh
  have hn : 0 < dg ((u • E) ∩ E) := by
    by_contra! h
    rw [nonpos_iff_eq_zero.mp h,zero_add] at hh
    exact hu.ne hh
  rw [← measure_preimage_mul dg u] at hn
  simpa only [preimage_inter,show (u * ·) ⁻¹' (u • E) = E by
    ext x; exact (smul_mem_smul_set_iff : u • x ∈ u • E ↔ x ∈ E)] using hn

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/- Select a positive-measure compact subset with the same span on
each of its positive-measure compact subsets. -/
omit [Group G] [IsTopologicalGroup G] [T2Space G] [BorelSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [dg.IsHaarMeasure] in
theorem compact_minimal (v : G → V) (A : Set G) (hA : 0 < dg A) (ha : IsCompact A) :
    ∃ E ⊆ A, IsCompact E ∧ 0 < dg E ∧ ∀ F ⊆ E, IsCompact F → 0 < dg F →
      Submodule.span ℝ (v '' F) = Submodule.span ℝ (v '' E) := by
  classical
  let p (n : ℕ) := ∃ E ⊆ A, IsCompact E ∧ 0 < dg E ∧
    Module.finrank ℝ (Submodule.span ℝ (v '' E)) = n
  have h : ∃ n, p n := ⟨_,A,Subset.rfl,ha,hA,rfl⟩
  obtain ⟨E,he,hc,hp,hd⟩ := Nat.find_spec h
  refine ⟨E,he,hc,hp,fun F hf hfc hF ↦ Submodule.eq_of_le_of_finrank_le
    (Submodule.span_mono (image_mono hf)) ?_⟩
  rw [hd]
  exact Nat.find_min' h ⟨F,hf.trans he,hfc,hF,rfl⟩

/-- A continuous function whose left translates lie in a fixed finite
dimensional space has either a whole component of zeros or a Haar-null
zero set. The representation and the group may be disconnected. -/
theorem coefficient_null_clopen {f : G → ℝ} (hc : Continuous f) (v : G → V)
    (u : G → V →ₗ[ℝ] ℝ) (he : ∀ g x, f (g*x) = u g (v x))
    (hn : ∀ U : Set G, IsClopen U → U.Nonempty → ∃ y ∈ U, f y ≠ 0) :
    ∀ᵐ x ∂dg, f x ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq,not_not]
  by_contra h
  obtain ⟨A,ha,hcA,hpA⟩ := (isClosed_eq hc (continuous_const (y := 0))).measurableSet.exists_lt_isCompact
    (lt_of_le_of_ne (bot_le : 0 ≤ dg {x | f x = 0}) (Ne.symm h))
  obtain ⟨E,heA,hcE,hpE,hmin⟩ := compact_minimal dg v A hpA hcA
  let S := {g : G | ∀ x ∈ E, f (g*x) = 0}
  have hs : IsClopen S := by
    constructor
    · simp only [S,ofPred_forall]
      exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
        isClosed_eq (hc.comp (continuous_id'.mul continuous_const)) continuous_const
    · refine isOpen_iff_mem_nhds.mpr fun g hg ↦ ?_
      have ht : Tendsto (fun y : G ↦ g⁻¹*y) (𝓝 g) (𝓝 1) := by
        simpa [Pi.mul_def] using ((continuous_const (y := g⁻¹)).mul continuous_id').tendsto g
      filter_upwards [ht.eventually (overlap dg hcE hpE)] with y hy
      let F := E ∩ (g⁻¹*y * ·) ⁻¹' E
      have hF : IsCompact F := hcE.inter_right
        (hcE.isClosed.preimage (continuous_const.mul continuous_id'))
      have hv : Submodule.span ℝ (v '' E) ≤ LinearMap.ker (u y) := by
        rw [← hmin F inter_subset_left hF hy,Submodule.span_le]
        rintro _ ⟨x,hx,rfl⟩
        rw [SetLike.mem_coe,LinearMap.mem_ker,← he]
        simpa only [← mul_assoc,mul_inv_cancel_left,mul_inv_cancel,one_mul] using
          hg ((g⁻¹*y) * x) hx.2
      intro x hx
      rw [he]
      exact hv (Submodule.subset_span (mem_image_of_mem v hx))
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hpE.ne'
  have h₁ : 1 ∈ S := fun z hz ↦ by rw [one_mul]; exact ha (heA hz)
  have h₂ : IsClopen ((· * x⁻¹) ⁻¹' S) := hs.preimage (continuous_id'.mul continuous_const)
  obtain ⟨y,hy,hny⟩ := hn _ h₂ ⟨x,by simpa⟩
  have h₃ : y * x⁻¹ ∈ S := hy
  exact hny (by simpa only [mul_assoc,inv_mul_cancel,mul_one] using h₃ x hx)

theorem coefficient_null {f : G → ℝ} (hc : Continuous f) (v : G → V)
    (u : G → V →ₗ[ℝ] ℝ) (he : ∀ g x, f (g*x) = u g (v x))
    (hn : ∀ x : G, ∃ y ∈ connectedComponent x, f y ≠ 0) :
    ∀ᵐ x ∂dg, f x ≠ 0 := by
  apply coefficient_null_clopen dg hc v u he
  rintro U hu ⟨x,hx⟩
  obtain ⟨y,hy,h⟩ := hn x
  exact ⟨y,hu.connectedComponent_subset hx hy,h⟩

end BMSZ.Analysis.Positive.ClassicalRoots
