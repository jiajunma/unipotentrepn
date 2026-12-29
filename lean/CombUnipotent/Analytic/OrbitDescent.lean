import CombUnipotent.Analytic.IntegralImages
import CombUnipotent.Analytic.DefectTests
import CombUnipotent.Analytic.ComparisonCenter
import CombUnipotent.Analytic.ComparisonOrbits
import CombUnipotent.Analytic.Derivatives
import CombUnipotent.Analytic.PrincipalWitness

/-! # Obstructions for the image of a represented orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem represented_image_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLieHom.toLinearMap) (hf : Function.Surjective φ) (O : Set L)
    (h e f : L) :
    Represents E (A '' O) (A h) (A e) (A f) ↔ Represents D O h e f := by
  have ho : A '' adjointOrbit D e = adjointOrbit E (A e) :=
    orbit_image_surjective D E φ A.toLieHom.toLinearMap hc hf e
  unfold Represents
  rw [map_triple_equiv A h e f, ← ho]
  exact and_congr_right fun _ => (Set.image_injective.mpr A.injective).eq_iff

theorem analytic_orbit_descent {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLieHom.toLinearMap) (hf : Function.Surjective φ) {p : L}
    {O : Set L} (ho : AnalyticOrbit D p O) :
    AnalyticOrbit E (A p) (A '' O) := by
  obtain ⟨h, e, f, r, ha⟩ := ho
  refine ⟨A h, A e, A f, ⟨(map_triple_equiv A h e f).2 r.1, ?_⟩, ?_⟩
  · rw [r.2]
    exact orbit_image_surjective D E φ A.toLieHom.toLinearMap hc hf e
  · exact even_map_surjective D E φ A.toLieHom hc A.surjective ha

theorem triple_orbit_surjection {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLieHom.toLinearMap) (hf : Function.Surjective φ) {P : Set M}
    {h e f : M} (s : Represents E P h e f) :
    ∃ O : Set L, Represents D O (A.symm h) (A.symm e) (A.symm f) ∧ A '' O = P := by
  refine ⟨adjointOrbit D (A.symm e), ⟨(map_triple_equiv A.symm h e f).mpr s.1, rfl⟩, ?_⟩
  have horb := orbit_image_surjective D E φ A.toLieHom.toLinearMap hc hf (A.symm e)
  change A '' adjointOrbit D (A.symm e) = adjointOrbit E (A (A.symm e)) at horb
  rw [A.apply_symm_apply] at horb
  exact horb.trans s.2.symm

theorem orbits_detect_kernel {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLieHom.toLinearMap) (hf : Function.Surjective φ) (x : L) :
    (∀ y ∈ adjointOrbit D x, A y = A x) ↔ ∀ k : H, E.adj k (A x) = A x := by
  constructor
  · intro h k
    obtain ⟨g, rfl⟩ := hf k
    exact (intertwines_adjoint D E φ A.toLieHom.toLinearMap hc g x).symm.trans
      (h (D.adj g x) ⟨g, rfl⟩)
  · intro h y hy
    obtain ⟨g, rfl⟩ := hy
    exact (intertwines_adjoint D E φ A.toLieHom.toLinearMap hc g x).trans
      (h (φ g))

end BMSZ.Counting.Analytic
