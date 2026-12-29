import CombUnipotent.Analytic.Independent

/-! # Tests on represented orbits and principal invariance -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

/-- A compatible pair preserving the principal orbit fixes its principal exponential. -/
theorem principal_invariant {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] (σ : G ≃* G) (A : L ≃ₗ[ℂ] L) (ha : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆)
    (compat : ∀ x, σ (D.exp x) = D.exp (A x)) {p u v : L} (hp : PrincipalGenerators p)
    (t : Triple p u v) (hA : A u ∈ adjointOrbit D u) :
    σ (neutralExp D p) = neutralExp D p := by
  rw [exp_intertwine D σ A compat p]
  exact principal_independent D hp t (triple_transport A ha t) hA

theorem integral_principal_choice {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G]
    [PreconnectedSpace G] [T2Space G] {p u v : L} (hp : PrincipalGenerators p) (t : Triple p u v)
    {p' u' v' : L} (s : Triple p' u' v') (hu : u' ∈ adjointOrbit D u) (x : L) :
    AnalyticallyIntegral D p' x ↔ AnalyticallyIntegral D p x := by
  unfold AnalyticallyIntegral
  rw [principal_independent D hp t s hu]

/-- Test Definition 2.4(b) on any representative of the orbit. -/
theorem analytic_orbit_spec {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] {p : L} (hp : PrincipalGenerators p) {O : Set L} {h e f : L}
    (r : Represents D O h e f) :
    AnalyticOrbit D p O ↔ AnalyticallyEven D p h := by
  constructor
  · rintro ⟨h', e', f', s, hw⟩
    have he : e' ∈ adjointOrbit D e := by
      rw [← r.2, s.2]
      exact ⟨1, by simp⟩
    exact (independent D hp r.1 s.1 he).mpr hw
  · intro hw
    exact ⟨h, e, f, r, hw⟩

theorem even_orbit_spec {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] {O : Set L} {h e f : L} (r : Represents D O h e f) :
    EvenOrbit D O ↔ EvenWeights h := by
  constructor
  · rintro ⟨h', e', f', s, hw⟩
    have he : e' ∈ adjointOrbit D e := by
      rw [← r.2, s.2]
      refine ⟨1, ?_⟩
      change D.adj 1 e' = e'
      simp
    exact (even_independent D r.1 s.1 he).mpr hw
  · intro hw
    exact ⟨h, e, f, r, hw⟩

end BMSZ.Counting.Analytic
