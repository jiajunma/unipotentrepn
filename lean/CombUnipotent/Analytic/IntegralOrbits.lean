import CombUnipotent.Analytic.GradingEquivalence
import CombUnipotent.Analytic.AdjointComparison
import CombUnipotent.Analytic.TripleComparison
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.AdLines
import CombUnipotent.Analytic.ObstructionGroup

/-! # Integrality on orbits and vanishing of the mapped obstruction group -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem semisimple_integral_orbit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) [IsTopologicalGroup G]
    [PreconnectedSpace G] {p x y : L} (hp : PrincipalGenerators p) (hy : y ∈ adjointOrbit D x) :
    AnalyticallyIntegral D p y ↔ AnalyticallyIntegral D p x := by
  constructor
  · intro hi
    obtain ⟨g, hg⟩ := orbit_symm D hy
    change D.adj g y = x at hg
    rw [← hg]
    exact integral_conjugate D g (principal_central D hp) hi
  · intro hi
    obtain ⟨g, hg⟩ := hy
    change D.adj g x = y at hg
    rw [← hg]
    exact integral_conjugate D g (principal_central D hp) hi

theorem kernel_group_test {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (p h : L) :
    defectGroup E (A p) (A h) = ⊥ ↔ defectGroup D p h ≤ φ.ker := by
  rw [← defect_group_map D E φ A hc p h]
  exact Subgroup.map_eq_bot_iff (defectGroup D p h) (f := φ)

end BMSZ.Counting.Analytic
