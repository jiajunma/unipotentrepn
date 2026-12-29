import CombUnipotent.Analytic.Group
import CombUnipotent.Analytic.Spectrum

/-! # Weight contractions, adjoint involutions and changes of representative -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

/-- Positive adjoint weights contract along the negative real ray. -/
theorem positive_contract {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {h v : L} (hv : v ∈ Submodule.span ℂ (positive h)) :
    Tendsto (fun n : ℕ => D.adj (D.exp (-(n : ℂ) • h)) v) atTop (𝓝 0) := by
  refine decay_span (fun n : ℕ => (D.adj (D.exp (-(n : ℂ) • h))).toLinearMap)
    (positive h) ?_ hv
  rintro x ⟨j, hj, hw⟩
  change Tendsto (fun n : ℕ => D.adj (D.exp (-(n : ℂ) • h)) x) atTop (𝓝 0)
  simp only [adjoint_weight D h x (j : ℂ) _ hw]
  simpa only [zero_smul] using (exp_negative_nat hj).smul_const x

theorem fix_self {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (h : L) (c : ℂ) :
    D.adj (D.exp (c • h)) h = h := by
  simpa only [mul_zero, Complex.exp_zero, one_smul] using
    adjoint_weight D h h 0 c (by rw [lie_self, zero_smul])

theorem neutral_central_transport {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) (g : G) (h : L) {z : G}
    (hz : z ∈ Subgroup.center G) :
    neutralExp D (D.adj g h) = z ↔ neutralExp D h = z := by
  rw [neutral_conjugate]
  have hfix : g * z * g⁻¹ = z := by
    rw [(Subgroup.mem_center_iff.mp hz) g, mul_assoc, mul_inv_cancel, mul_one]
  constructor
  · intro heq
    exact mul_left_cancel (mul_right_cancel (heq.trans hfix.symm))
  · intro heq
    rw [heq, hfix]

theorem analytic_equation {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (p : L) {h : L} (hs : SemisimpleElement h) :
    AnalyticallyEven D p h ↔ neutralExp D h = neutralExp D p := by
  rw [analytic_at_half]
  exact ⟨fun h' => h'.2, fun h' => ⟨semisimple_smul hs ((2 : ℂ)⁻¹), h'⟩⟩

/-- At a semisimple neutral element the adjoint exponential has order dividing two. -/
theorem neutral_involution {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {h e f : L} (t : IsSl2Triple h e f)
    (hs : SemisimpleElement h) :
    D.adj (neutralExp D h) ^ 2 = 1 := by
  classical
  apply LinearEquiv.ext
  intro x
  have H : ∀ v, ((D.adj (neutralExp D h)) ^ 2).toLinearMap v = v := by
    apply fixed_on_span ((D.adj (neutralExp D h)) ^ 2).toLinearMap (weights h) hs
    intro v hv
    change ∃ a : ℂ, ⁅h, v⁆ = a • v at hv
    rcases hv with ⟨a, ha⟩
    by_cases hv0 : v = 0
    · simp [hv0]
    · have haZ : ∃ n : ℤ, a = (n : ℂ) := integral_weight t hv0 ha
      have hw : D.adj (neutralExp D h) v =
          Complex.exp (π * Complex.I * a) • v := by
        simpa [neutralExp] using
          (adjoint_weight D h v a (π * Complex.I : ℂ) ha)
      have hAA : D.adj (neutralExp D h) (D.adj (neutralExp D h) v) = v := by
        rw [hw, map_smul, hw, smul_smul, ← pow_two,
          scalar_involution haZ, one_smul]
      simpa [pow_two] using hAA
  simpa [pow_two] using H x

theorem even_conjugate {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (g : G) (h : L) :
    EvenWeights (D.adj g h) ↔ EvenWeights h := by
  constructor
  · intro H a ha
    exact H a ((transport_weight (D.adj g) (D.bracket g) h a).mpr ha)
  · intro H a ha
    exact H a ((transport_weight (D.adj g) (D.bracket g) h a).mp ha)

/-- The principal grading forces trivial adjoint action of the principal exponential. -/
theorem principal_fixed {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {p : L} (hp : PrincipalGenerators p) :
    D.adj (neutralExp D p) = 1 := by
  refine fixed_lie_generators (D.adj (neutralExp D p)) (D.bracket _)
    {v : L | ⁅p, v⁆ = 0 ∨ ⁅p, v⁆ = (2 : ℂ) • v ∨ ⁅p, v⁆ = (-2 : ℂ) • v}
    hp ?_
  intro x hx
  have h : ∃ n : ℤ, ⁅p, x⁆ = (2 * (n : ℂ)) • x := by
    rcases hx with hx | hx | hx
    · exact ⟨0, by simpa using hx⟩
    · exact ⟨1, by simpa using hx⟩
    · exact ⟨-1, by simpa using hx⟩
  obtain ⟨n, hn⟩ := h
  unfold neutralExp
  rw [adjoint_weight D p x _ _ hn, (exp_pi_I_iff _).mpr ⟨n, rfl⟩, one_smul]

theorem positive_transport {L : Type*} [ComplexLie L] (A : L ≃ₗ[ℂ] L)
    (ha : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆) {h v : L} (hv : v ∈ Submodule.span ℂ (positive h)) :
    A v ∈ Submodule.span ℂ (positive (A h)) := by
  have hsub : positive h ⊆
      (Submodule.span ℂ (positive (A h))).comap A.toLinearMap := by
    intro x hx
    rcases hx with ⟨j, hj, hx⟩
    change A x ∈ Submodule.span ℂ (positive (A h))
    apply Submodule.subset_span
    refine ⟨j, hj, ?_⟩
    rw [← ha h x, hx, map_smul]
  exact (Submodule.span_le.mpr hsub) hv

theorem orbit_symm {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {x y : L} (hy : y ∈ adjointOrbit D x) :
    x ∈ adjointOrbit D y := by
  obtain ⟨g, rfl⟩ := hy
  refine ⟨g⁻¹, ?_⟩
  change (D.adj g⁻¹ * D.adj g) x = x
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

theorem orbit_trans {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {x y z : L} (hy : y ∈ adjointOrbit D x)
    (hz : z ∈ adjointOrbit D y) :
    z ∈ adjointOrbit D x := by
  obtain ⟨g, rfl⟩ := hy
  obtain ⟨k, rfl⟩ := hz
  refine ⟨k * g, ?_⟩
  change D.adj (k * g) x = D.adj k (D.adj g x)
  calc
    D.adj (k * g) x = (D.adj k * D.adj g) x := by rw [map_mul]
    _ = D.adj k (D.adj g x) := rfl

theorem orbit_change {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {e e' : L} (he : e' ∈ adjointOrbit D e) :
    adjointOrbit D e' = adjointOrbit D e := by
  obtain ⟨g, rfl⟩ := he
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u * g, ?_⟩
    change D.adj (u * g) e = D.adj u (D.adj g e)
    rw [map_mul]
    rfl
  · rintro ⟨u, rfl⟩
    refine ⟨u * g⁻¹, ?_⟩
    change (D.adj (u * g⁻¹) * D.adj g) e = D.adj u e
    rw [← map_mul, inv_mul_cancel_right]

theorem orbit_triple {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {e e' h f : L} (ht : Triple h e f)
    (he : e' ∈ adjointOrbit D e) :
    ∃ h' f', Triple h' e' f' := by
  obtain ⟨g, rfl⟩ := he
  exact ⟨D.adj g h, D.adj g f, triple_transport (D.adj g) (D.bracket g) ht⟩

end BMSZ.Counting.Analytic
