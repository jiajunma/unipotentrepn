import CombUnipotent.Analytic.ReferenceTransport
import CombUnipotent.Analytic.OrbitCriteria

/-! # Invariance from preservation of the principal orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem analytic_integral_preserved {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G]
    [PreconnectedSpace G] [T2Space G] (σ : G ≃* G) (A : L ≃ₗ⁅ℂ⁆ L)
    (hc : ExpCompatible D D σ.toMonoidHom A.toLieHom.toLinearMap) {p u v : L}
    (hp : PrincipalGenerators p) (t : Triple p u v) (ho : A u ∈ adjointOrbit D u) (x : L) :
    AnalyticallyIntegral D p (A x) ↔ AnalyticallyIntegral D p x := by
  have hs : σ (neutralExp D p) = neutralExp D p :=
    principal_invariant D σ A.toLinearEquiv (fun x y => A.map_lie x y) hc hp t ho
  exact integral_reference_transport D D σ.toMonoidHom A hc σ.injective (p := p) (q := p) hs x

theorem analytic_orbit_preserved {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G]
    [PreconnectedSpace G] [T2Space G] (σ : G ≃* G) (A : L ≃ₗ⁅ℂ⁆ L)
    (hc : ExpCompatible D D σ.toMonoidHom A.toLieHom.toLinearMap) {p u v : L}
    (hp : PrincipalGenerators p) (t : Triple p u v) (ho : A u ∈ adjointOrbit D u) (O : Set L) :
    AnalyticOrbit D p (A '' O) ↔ AnalyticOrbit D p O := by
  have hs : σ (neutralExp D p) = neutralExp D p :=
    principal_invariant D σ A.toLinearEquiv (fun x y => A.map_lie x y) hc hp t ho
  exact orbit_neutral_transport D D σ A hc hs O

end BMSZ.Counting.Analytic
