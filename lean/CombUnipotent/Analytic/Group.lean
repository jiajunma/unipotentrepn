import CombUnipotent.Analytic.Data
import CombUnipotent.Analytic.Pieces

/-! # Local exponential charts and the neutral exponential -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

/-- The adjoint exponential restricts to the scalar exponential on each weight space. -/
theorem adjoint_weight {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (h v : L) (a b : ℂ) (hv : ⁅h, v⁆ = a • v) :
    D.adj (D.exp (b • h)) v = Complex.exp (b * a) • v := by
  rw [D.adj_exp]
  letI : CompleteSpace L := FiniteDimensional.complete ℂ L
  apply exp_on_weight
  change ⁅b • h, v⁆ = (b * a) • v
  rw [smul_lie, hv, smul_smul]

/-- A neighborhood of the identity generates a connected group. -/
theorem exponential_generation {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G]
    [PreconnectedSpace G] :
    Subgroup.closure (Set.range D.exp) = ⊤ := by
  let K := Subgroup.closure (Set.range D.exp)
  have hK : (K : Set G) ∈ 𝓝 (1 : G) :=
    Filter.mem_of_superset D.full Subgroup.subset_closure
  have h : IsOpen (K : Set G) := K.isOpen_of_mem_nhds hK
  have c : IsClopen (K : Set G) := ⟨K.isClosed_of_isOpen h, h⟩
  have hu : (K : Set G) = Set.univ := c.eq_univ ⟨1, K.one_mem⟩
  exact SetLike.ext' hu

/-- Local injectivity at zero detects the action of a central element. -/
theorem adjoint_center {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {g : G} (hg : g ∈ Subgroup.center G) :
    D.adj g = 1 := by
  obtain ⟨U, hU, hinj⟩ := D.chart
  apply LinearEquiv.ext
  intro x
  change D.adj g x = x
  have hsmall : ∀ y : L, ∀ᶠ c : ℂ in 𝓝[≠] (0 : ℂ), c • y ∈ U := by
    intro y
    have hcont : Continuous (fun c : ℂ => c • y) := by fun_prop
    have htend : Tendsto (fun c : ℂ => c • y) (𝓝[≠] (0 : ℂ)) (𝓝 (0 : L)) := by
      simpa using (hcont.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
    exact htend hU
  have hne : ∀ᶠ c : ℂ in 𝓝[≠] (0 : ℂ), c ≠ 0 := self_mem_nhdsWithin
  obtain ⟨c, hc, h1, h2⟩ := (hne.and ((hsmall (D.adj g x)).and (hsmall x))).exists
  apply (smul_right_injective L hc)
  refine hinj h1 h2 ?_
  rw [← map_smul, D.conjugate]
  rw [← Subgroup.mem_center_iff.mp hg (D.exp (c • x)), mul_assoc, mul_inv_cancel, mul_one]

theorem neutral_conjugate {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (g : G) (h : L) :
    neutralExp D (D.adj g h) = g * neutralExp D h * g⁻¹ := by
  unfold neutralExp
  rw [← map_smul, D.conjugate]

theorem central_limit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [T2Space G] (g : ℕ → G) {x y : L}
    (hlim : Tendsto (fun n => D.adj (g n) x) atTop (𝓝 y))
    (hz : neutralExp D x ∈ Subgroup.center G) :
    neutralExp D y = neutralExp D x := by
  have hc : Continuous (neutralExp D) := by
    unfold neutralExp
    exact D.continuous_exp.comp (continuous_const.smul continuous_id)
  apply closed_central_value (neutralExp D) hc hz (fun n => D.adj (g n) x) g hlim
  intro n
  unfold neutralExp
  rw [← map_smul]
  exact D.conjugate (g n) _

theorem semisimple_smul {L : Type*} [ComplexLie L] {h : L} (hh : SemisimpleElement h) (b : ℂ) :
    SemisimpleElement (b • h) := by
  unfold SemisimpleElement at hh ⊢
  apply eq_top_iff.mpr
  refine le_trans (le_of_eq hh.symm) (Submodule.span_mono ?_)
  rintro v ⟨a, ha⟩
  exact ⟨b * a, by rw [smul_lie, ha, smul_smul]⟩

theorem analytic_at_half {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (p h : L) :
    AnalyticallyEven D p h ↔ SemisimpleElement ((2 : ℂ)⁻¹ • h) ∧ neutralExp D h = neutralExp D p := by
  simp only [AnalyticallyEven, AnalyticallyIntegral, neutralExp, integral_half h]

theorem zero_analytic {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (p : L) :
    AnalyticallyEven D p 0 ↔ neutralExp D p = 1 := by
  unfold AnalyticallyEven AnalyticallyIntegral SemisimpleElement
  simp only [smul_zero, zero_span L, D.exp_zero, true_and, eq_comm]

theorem principal_derived {L : Type*} [ComplexLie L] (p : L) (c u d : Set L)
    (hc : ∀ x ∈ c, ⁅p, x⁆ = 0) (hu : ∀ x ∈ u, ⁅p, x⁆ = (2 : ℂ) • x)
    (hd : ∀ x ∈ d, ⁅p, x⁆ = (-2 : ℂ) • x) (gen : LieSubalgebra.lieSpan ℂ L (c ∪ u ∪ d) = ⊤) :
    PrincipalGenerators p := by
  unfold PrincipalGenerators
  apply eq_top_iff.mpr
  refine le_trans (le_of_eq gen.symm) ?_
  apply LieSubalgebra.lieSpan_le.mpr
  intro x hx
  refine LieSubalgebra.subset_lieSpan ?_
  rcases hx with (hx | hx) | hx
  · exact Or.inl (hc x hx)
  · exact Or.inr (Or.inl (hu x hx))
  · exact Or.inr (Or.inr (hd x hx))

theorem exp_intertwine {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (σ : G ≃* G) (A : L ≃ₗ[ℂ] L)
    (compat : ∀ x, σ (D.exp x) = D.exp (A x)) (p : L) :
    σ (neutralExp D p) = neutralExp D (A p) := by
  unfold neutralExp
  rw [compat, map_smul]

end BMSZ.Counting.Analytic
