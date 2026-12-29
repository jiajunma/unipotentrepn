import CombUnipotent.Analytic.GradingEquivalence
import CombUnipotent.Analytic.AdjointComparison
import CombUnipotent.Analytic.TripleComparison
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.AdLines
import CombUnipotent.Analytic.ObstructionGroup

/-! # Surjective images of orbits and minimum centralizer dimensions -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem orbit_subset_compatible {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (e : L) :
    A '' adjointOrbit D e ⊆ adjointOrbit E (A e) := by
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact ⟨φ k, (intertwines_adjoint D E φ A hc k e).symm⟩

theorem orbit_image_surjective {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hf : Function.Surjective φ) (e : L) :
    A '' adjointOrbit D e = adjointOrbit E (A e) := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
    exact ⟨φ k, (intertwines_adjoint D E φ A hc k e).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨k, rfl⟩ := hf h
    exact ⟨D.adj k e, ⟨k, rfl⟩, intertwines_adjoint D E φ A hc k e⟩

end BMSZ.Counting.Analytic
