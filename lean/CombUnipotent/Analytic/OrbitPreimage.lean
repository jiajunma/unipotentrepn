import CombUnipotent.Analytic.IntegralImages
import CombUnipotent.Analytic.DefectTests
import CombUnipotent.Analytic.ComparisonCenter
import CombUnipotent.Analytic.ComparisonOrbits
import CombUnipotent.Analytic.Derivatives
import CombUnipotent.Analytic.PrincipalWitness
import CombUnipotent.Analytic.DefectLattice

/-! # Central lines and the defect group of an orbit preimage -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem central_line_criterion {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hf : Function.Surjective φ) (hi : Function.Injective A) (x : L) :
    (∀ z : ℂ, E.exp (z • A x) ∈ Subgroup.center H) ↔ ∀ z : ℂ, D.exp (z • x) ∈ Subgroup.center G := by
  rw [exp_center_lines E (A x), exp_center_lines D x]
  constructor
  · intro h k
    apply hi
    rw [intertwines_adjoint D E φ A hc k x]
    exact h (φ k)
  · intro h k
    obtain ⟨g, rfl⟩ := hf k
    rw [← intertwines_adjoint D E φ A hc g x, h g]

theorem orbit_defect_preimage {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLieHom.toLinearMap) [IsTopologicalGroup H] [PreconnectedSpace H]
    [T2Space H] {p : L} (hp : PrincipalGenerators p) {P : Set M} {h e f : L}
    (s : Represents E P (A h) (A e) (A f)) :
    AnalyticOrbit E (A p) P ↔ defectGroup D p h ≤ φ.ker := by
  rw [analytic_orbit_spec E ((generators_equiv A p).mpr hp) s,
    even_image_iff D E φ A hc p ((map_triple_equiv A h e f).mp s.1)]
  exact (defect_le_iff D φ.ker p h).symm

end BMSZ.Counting.Analytic
