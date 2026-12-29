import CombUnipotent.Analytic.DifferentialComparison
import CombUnipotent.Analytic.OrbitDescent
import CombUnipotent.Analytic.PrincipalGeometry
import CombUnipotent.Analytic.DefectLattice

/-! # The image of the period group and of a represented analytic orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem automorphism_period_group {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G]
    [PreconnectedSpace G] [T2Space G] (σ : G ≃* G) (A : L ≃ₗ⁅ℂ⁆ L)
    (hc : ExpCompatible D D σ.toMonoidHom A.toLieHom.toLinearMap) {p u v : L}
    (w : PrincipalWitness p u v) (ho : A u ∈ adjointOrbit D u) (h : L) :
    (defectGroup D p h).map σ.toMonoidHom = defectGroup D p (A h) := by
  unfold defectGroup
  rw [MonoidHom.map_closure, Set.image_singleton]
  have hf : σ.toMonoidHom (neutralDefect D p h) = neutralDefect D p (A h) :=
    principal_defect_fixed D σ A hc w ho h
  rw [hf]

theorem analytic_orbit_isomorphism {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (σ : G ≃* H) (A : L ≃ₗ⁅ℂ⁆ M) (hc : ExpCompatible D E σ.toMonoidHom A.toLieHom.toLinearMap)
    [IsTopologicalGroup G] [PreconnectedSpace G] [T2Space G] [IsTopologicalGroup H]
    [PreconnectedSpace H] [T2Space H] (hu : UniquePrincipal E) {p u v : L}
    (w : PrincipalWitness p u v) {q x y : M} (s : PrincipalWitness q x y) {O : Set L} {h e f : L}
    (r : Represents D O h e f) :
    AnalyticOrbit E q (A '' O) ↔ AnalyticOrbit D p O := by
  have hpq : σ (neutralExp D p) = neutralExp E q :=
    principal_map_neutral D E σ.toMonoidHom A hc hu w s
  have r' := (represented_image_iff D E σ.toMonoidHom A hc σ.surjective O h e f).mpr r
  have hcompat : σ (neutralExp D h) = neutralExp E (A h) := by
    have h0 := hc ((π * Complex.I : ℂ) • h)
    change σ (neutralExp D h) = E.exp (A ((π * Complex.I : ℂ) • h)) at h0
    rw [map_smul] at h0
    exact h0
  rw [analytic_orbit_spec E s.2.1 r', analytic_orbit_spec D w.2.1 r,
    analytic_equation E q (h := A h) (neutral_span r'.1),
    analytic_equation D p (h := h) (neutral_span r.1),
    ← hcompat, ← hpq]
  exact σ.injective.eq_iff

end BMSZ.Counting.Analytic
