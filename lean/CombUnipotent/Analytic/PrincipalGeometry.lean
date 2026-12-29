import CombUnipotent.Analytic.IntegralImages
import CombUnipotent.Analytic.DefectTests
import CombUnipotent.Analytic.ComparisonCenter
import CombUnipotent.Analytic.ComparisonOrbits
import CombUnipotent.Analytic.Derivatives
import CombUnipotent.Analytic.PrincipalWitness

/-! # Principal generators, minimal centralizers and holomorphic comparison -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem witness_lie_equiv {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L ≃ₗ⁅ℂ⁆ M)
    (p u v : L) :
    PrincipalWitness (A p) (A u) (A v) ↔ PrincipalWitness p u v := by
  unfold PrincipalWitness
  rw [map_triple_equiv A p u v, generators_equiv A p, minimal_centralizer_equiv A u]

theorem principal_choice_unique {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] (hu : UniquePrincipal D) {p u v : L} (w : PrincipalWitness p u v) {q x y : L}
    (s : PrincipalWitness q x y) :
    neutralExp D q = neutralExp D p := by
  exact principal_independent D w.2.1 w.1 s.1 (hu p u v q x y w.1 s.1 w.2.2 s.2.2)

theorem principal_integrality_unique {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G]
    [PreconnectedSpace G] [T2Space G] (hu : UniquePrincipal D) {p u v : L}
    (w : PrincipalWitness p u v) {q x y : L} (s : Triple q x y) (hx : MinimalCentralizer x) (a : L) :
    AnalyticallyIntegral D q a ↔ AnalyticallyIntegral D p a := by
  exact integral_principal_choice D w.2.1 w.1 s (hu p u v q x y w.1 s w.2.2 hx) a

theorem principal_aut_fixed {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] (σ : G ≃* G) (A : L ≃ₗ⁅ℂ⁆ L)
    (hc : ExpCompatible D D σ.toMonoidHom A.toLieHom.toLinearMap) (hu : UniquePrincipal D)
    {p u v : L} (w : PrincipalWitness p u v) :
    σ (neutralExp D p) = neutralExp D p := by
  apply principal_invariant D σ A.toLinearEquiv (fun x y => A.map_lie x y) hc w.2.1 w.1
  exact hu p u v (A p) (A u) (A v) w.1
    ((map_triple_equiv A p u v).2 w.1) w.2.2
    ((minimal_centralizer_equiv A u).2 w.2.2)

theorem unique_principal_reflect {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M) (hc : ExpCompatible D E φ A.toLieHom.toLinearMap)
    (hf : Function.Surjective φ) (hu : UniquePrincipal E) :
    UniquePrincipal D := by
  intro p u v q x y hpuv hqxy humin hxmin
  apply orbit_membership_reflect D E φ A.toLieHom.toLinearMap hc hf A.injective
  exact hu (A p) (A u) (A v) (A q) (A x) (A y)
    ((map_triple_equiv A p u v).mpr hpuv)
    ((map_triple_equiv A q x y).mpr hqxy)
    ((minimal_centralizer_equiv A u).mpr humin)
    ((minimal_centralizer_equiv A x).mpr hxmin)

theorem unique_principal_push {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLieHom.toLinearMap) (hu : UniquePrincipal D) :
    UniquePrincipal E := by
  intro p u v q x y hp hq hu' hx
  have h := hu (A.symm p) (A.symm u) (A.symm v)
    (A.symm q) (A.symm x) (A.symm y)
    ((map_triple_equiv A.symm p u v).mpr hp)
    ((map_triple_equiv A.symm q x y).mpr hq)
    ((minimal_centralizer_equiv A.symm u).mpr hu')
    ((minimal_centralizer_equiv A.symm x).mpr hx)
  have h' := orbit_subset_compatible D E φ A.toLieHom.toLinearMap hc
    (A.symm u) (Set.mem_image_of_mem A.toLieHom.toLinearMap h)
  change A (A.symm x) ∈ adjointOrbit E (A (A.symm u)) at h'
  simpa using h'

end BMSZ.Counting.Analytic
