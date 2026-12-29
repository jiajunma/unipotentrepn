import CombUnipotent.Analytic.Criterion

/-! # Integrality, neutral limits and the evenness of orbits -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem integral_spectrum {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {p x : L} (hp : PrincipalGenerators p)
    (hi : AnalyticallyIntegral D p x) {v : L} (hv : v ≠ 0) {a : ℂ} (ha : ⁅x, v⁆ = a • v) :
    ∃ n : ℤ, a = (n : ℂ) := by
  have he : Complex.exp ((2 * π * Complex.I : ℂ) * a) = 1 := by
    apply smul_left_injective ℂ hv
    change Complex.exp ((2 * π * Complex.I : ℂ) * a) • v = (1 : ℂ) • v
    rw [← adjoint_weight D x v a (2 * π * Complex.I) ha, one_smul, hi.2,
      principal_fixed D hp]
    rfl
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  refine ⟨n, ?_⟩
  have hne : (2 * π * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply mul_left_cancel₀ hne
  exact hn.trans (mul_comm _ _)

theorem orbit_transport {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) (σ : G ≃* G) (A : L ≃ₗ[ℂ] L)
    (ha : ∀ g x, A (D.adj g x) = D.adj (σ g) (A x)) (x : L) :
    A '' adjointOrbit D x = adjointOrbit D (A x) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨z, ⟨g, rfl⟩, rfl⟩
    exact ⟨σ g, (ha g x).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := σ.surjective h
    exact ⟨D.adj g x, ⟨g, rfl⟩, ha g x⟩

theorem faithful_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G] :
    Function.Injective D.adj ↔ Subgroup.center G = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff D.adj, kernel_eq_center D]

/-- Contraction of the difference for two triples over a common raising element. -/
theorem neutral_limit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {h e f h' f' : L} (t : Triple h e f)
    (s : Triple h' e f') :
    Tendsto (fun n : ℕ => D.adj (D.exp (-(n : ℂ) • h)) h') atTop (𝓝 h) := by
  apply positive_limit D
  by_cases he : e = 0
  · rw [(zero_orbit t he).1, (zero_orbit s he).1, sub_self]
    exact Submodule.zero_mem _
  · rcases t with t | t
    · rcases s with s | s
      · have hd := neutral_difference t s
        exact highest_positive t hd.1 (LinearMap.mem_ker.mp hd.2)
      · exact (he s.2.1).elim
    · exact (he t.2.1).elim

theorem orbit_even {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {p : L} (hp : PrincipalGenerators p) (O : Set L) :
    AnalyticOrbit D p O → EvenOrbit D O := by
  rintro ⟨h, e, f, hrep, ha⟩
  exact ⟨h, e, f, hrep, analytic_even D hp ha⟩

theorem orbit_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {p : L} (hp : PrincipalGenerators p) (O : Set L)
    (hj : Function.Injective D.adj) :
    AnalyticOrbit D p O ↔ EvenOrbit D O := by
  constructor
  · rintro ⟨h, e, f, hr, he⟩
    exact ⟨h, e, f, hr, (analytic_iff D hp hr.1 hj).mp he⟩
  · rintro ⟨h, e, f, hr, he⟩
    exact ⟨h, e, f, hr, (analytic_iff D hp hr.1 hj).mpr he⟩

end BMSZ.Counting.Analytic
