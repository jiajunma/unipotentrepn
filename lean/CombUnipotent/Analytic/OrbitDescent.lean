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

theorem orbit_image_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLieHom.toLinearMap) [IsTopologicalGroup H] [PreconnectedSpace H]
    [T2Space H] (hf : Function.Surjective φ) {p : L} (hp : PrincipalGenerators p) {O : Set L}
    {h e f : L} (r : Represents D O h e f) :
    AnalyticOrbit E (A p) (A '' O) ↔ neutralDefect D p h ∈ φ.ker := by
  have ho : A '' adjointOrbit D e = adjointOrbit E (A e) :=
    orbit_image_surjective D E φ A.toLieHom.toLinearMap hc hf e
  have r' : Represents E (A '' O) (A h) (A e) (A f) := by
    refine ⟨(map_triple_equiv A h e f).mpr r.1, ?_⟩
    rw [r.2]
    exact ho
  exact (analytic_orbit_spec E ((generators_equiv A p).mpr hp) r').trans
    (even_image_iff D E φ A hc p r.1)

theorem even_orbit_image_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M)
    (hc : ExpCompatible D E φ A.toLieHom.toLinearMap) [IsTopologicalGroup G] [PreconnectedSpace G]
    [T2Space G] [IsTopologicalGroup H] [PreconnectedSpace H] [T2Space H] (hf : Function.Surjective φ)
    {O : Set L} {h e f : L} (r : Represents D O h e f) :
    EvenOrbit E (A '' O) ↔ EvenOrbit D O := by
  have ho : A '' adjointOrbit D e = adjointOrbit E (A e) :=
    orbit_image_surjective D E φ A.toLieHom.toLinearMap hc hf e
  have r' : Represents E (A '' O) (A h) (A e) (A f) :=
    ⟨(map_triple_equiv A h e f).2 r.1, by rw [r.2]; exact ho⟩
  exact (even_orbit_spec E r').trans ((even_lie_equiv A h).trans (even_orbit_spec D r).symm)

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

theorem orbit_set_injective {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hf : Function.Surjective φ) (hi : Function.Injective A) (x y : L) :
    adjointOrbit E (A x) = adjointOrbit E (A y) ↔ adjointOrbit D x = adjointOrbit D y := by
  rw [← orbit_image_surjective D E φ A hc hf x,
    ← orbit_image_surjective D E φ A hc hf y]
  constructor
  · intro h
    have h' := congrArg (fun s : Set M => A ⁻¹' s) h
    simpa only [Set.preimage_image_eq _ hi] using h'
  · intro h
    exact congrArg (fun s : Set L => A '' s) h

end BMSZ.Counting.Analytic
