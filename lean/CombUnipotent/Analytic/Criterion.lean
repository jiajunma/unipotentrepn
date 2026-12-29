import CombUnipotent.Analytic.Grading
import CombUnipotent.Analytic.Positive
import CombUnipotent.Analytic.Orbit

/-! # Central obstruction and the faithful converse -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem positive_limit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {h y : L}
    (hy : y - h ∈ Submodule.span ℂ (positive h)) :
    Tendsto (fun n : ℕ => D.adj (D.exp (-(n : ℂ) • h)) y) atTop (𝓝 h) := by
  refine attract_fixed (fun n => (D.adj (D.exp (-(n : ℂ) • h))).toLinearMap)
    (x := h) (y := y) ?_ ?_
  · intro n
    exact fix_self D h (-(n : ℂ))
  · exact positive_contract D hy

/-- Centrality follows from the principal generating spaces and connectedness. -/
theorem principal_central {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    {p : L} (hp : PrincipalGenerators p) :
    neutralExp D p ∈ Subgroup.center G := by
  exact kernel_center D (principal_fixed D hp)

theorem kernel_eq_center {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G] :
    D.adj.ker = Subgroup.center G := by
  apply Subgroup.ext
  intro g
  rw [MonoidHom.mem_ker]
  exact ⟨kernel_center D, adjoint_center D⟩

theorem central_iff_even {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    {h : L} (hs : SemisimpleElement h) :
    neutralExp D h ∈ Subgroup.center G ↔ EvenWeights h := by
  constructor
  · intro hg
    exact even_of_fixed D (adjoint_center D hg)
  · intro he
    exact kernel_center D (fixed_of_even D hs he)

theorem neutral_square_central {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G]
    [PreconnectedSpace G] {h e f : L} (t : Triple h e f) :
    neutralExp D h ^ 2 ∈ Subgroup.center G := by
  apply kernel_center D
  rw [map_pow]
  rcases t with t | ⟨rfl, _, _⟩
  · exact neutral_involution D t (neutral_span (h := h) (e := e) (f := f) (Or.inl t))
  · simp [neutralExp, D.exp_zero]

/-- Counting v4, Remarks 2.5(iii), forward implication. -/
theorem analytic_even {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {p h : L} (hp : PrincipalGenerators p)
    (he : AnalyticallyEven D p h) :
    EvenWeights h := by
  apply even_of_fixed D
  rw [((analytic_at_half D p h).mp he).2]
  exact principal_fixed D hp

/-- Counting v4, Remarks 2.5(iii) for faithful adjoint action, including the zero triple. -/
theorem analytic_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {p h e f : L} (hp : PrincipalGenerators p)
    (t : Triple h e f) (hj : Function.Injective D.adj) :
    AnalyticallyEven D p h ↔ EvenWeights h := by
  have hs : SemisimpleElement h := neutral_span t
  rw [analytic_equation D p hs]
  constructor
  · intro ha
    apply even_of_fixed D
    rw [ha, principal_fixed D hp]
  · intro he
    exact hj ((fixed_of_even D hs he).trans (principal_fixed D hp).symm)

theorem analytic_conjugate {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    (g : G) {p h e f : L} (hp : PrincipalGenerators p) (t : Triple h e f) :
    AnalyticallyEven D p (D.adj g h) ↔ AnalyticallyEven D p h := by
  have hs : SemisimpleElement h := neutral_span t
  have hs' : SemisimpleElement (D.adj g h) :=
    neutral_span (triple_transport (D.adj g) (D.bracket g) t)
  rw [analytic_equation D p hs', analytic_equation D p hs]
  exact neutral_central_transport D g h (kernel_center D (principal_fixed D hp))

theorem even_obstruction {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    {p h e f : L} (hp : PrincipalGenerators p) (t : Triple h e f) (hw : EvenWeights h) :
    neutralExp D h * (neutralExp D p)⁻¹ ∈ Subgroup.center G ∧ (AnalyticallyEven D p h ↔ neutralExp D h * (neutralExp D p)⁻¹ = 1) := by
  have hs : SemisimpleElement h := neutral_span t
  refine ⟨?_, ?_⟩
  · exact (Subgroup.center G).mul_mem
      (kernel_center D (fixed_of_even D hs hw))
      ((Subgroup.center G).inv_mem (kernel_center D (principal_fixed D hp)))
  · rw [analytic_equation D p hs, mul_inv_eq_one]

theorem integral_conjugate {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (g : G) {p x : L}
    (hz : neutralExp D p ∈ Subgroup.center G) (hi : AnalyticallyIntegral D p x) :
    AnalyticallyIntegral D p (D.adj g x) := by
  constructor
  · apply eq_top_iff.mpr
    intro y hy
    clear hy
    obtain ⟨z, rfl⟩ := (D.adj g).surjective y
    have hz' : z ∈ Submodule.span ℂ (weights x) := by
      rw [show Submodule.span ℂ (weights x) = ⊤ from hi.1]
      exact Submodule.mem_top
    induction hz' using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨a, ha⟩ := hv
      apply Submodule.subset_span
      exact ⟨a, by rw [← D.bracket, ha, map_smul]⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add u v _ _ hu hv =>
      rw [map_add]
      exact Submodule.add_mem _ hu hv
    | smul a v _ hv =>
      rw [map_smul]
      exact Submodule.smul_mem _ a hv
  · rw [← map_smul, D.conjugate, hi.2, Subgroup.mem_center_iff.mp hz g,
      mul_assoc, mul_inv_cancel, mul_one]

theorem analytic_aut {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (σ : G ≃* G) (A : L ≃ₗ[ℂ] L)
    (ha : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆) (compat : ∀ x, σ (D.exp x) = D.exp (A x)) {p h : L}
    (he : AnalyticallyEven D p h) :
    AnalyticallyEven D (A p) (A h) := by
  rw [analytic_at_half] at he ⊢
  refine ⟨?_, ?_⟩
  · rw [← map_smul]
    unfold SemisimpleElement
    apply eq_top_iff.mpr
    intro y hy
    clear hy
    obtain ⟨x, rfl⟩ := A.surjective y
    have hx : x ∈ Submodule.span ℂ (weights ((2 : ℂ)⁻¹ • h)) := by
      rw [show Submodule.span ℂ (weights ((2 : ℂ)⁻¹ • h)) = ⊤ from he.1]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      apply Submodule.subset_span
      obtain ⟨a, ha'⟩ := hx
      exact ⟨a, by rw [← ha, ha', map_smul A a x]⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add x y _ _ ihx ihy =>
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
    | smul a x _ ih =>
      rw [map_smul A a x]
      exact Submodule.smul_mem _ a ih
  · rw [← exp_intertwine D σ A compat, ← exp_intertwine D σ A compat, he.2]

end BMSZ.Counting.Analytic
