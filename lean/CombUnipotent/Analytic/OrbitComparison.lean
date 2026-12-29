import CombUnipotent.Analytic.DifferentialComparison
import CombUnipotent.Analytic.OrbitDescent
import CombUnipotent.Analytic.PrincipalGeometry
import CombUnipotent.Analytic.DefectLattice

/-! # Functorial obstruction tests for a represented orbit -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem orbit_after_faithful_comparison {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M) (hc : ExpCompatible D E φ A.toLieHom.toLinearMap)
    [IsTopologicalGroup G] [PreconnectedSpace G] [T2Space G] [IsTopologicalGroup H]
    [PreconnectedSpace H] [T2Space H] {p : L} (hp : PrincipalGenerators p) {O : Set L} {h e f : L}
    (r : Represents D O h e f) (hf : Function.Injective E.adj) :
    AnalyticOrbit E (A p) (A '' O) ↔ EvenOrbit D O := by
  have hφ : Function.Surjective φ :=
    compatible_surjective D E φ A.toLieHom.toLinearMap hc A.surjective
  exact (orbit_iff E ((generators_equiv A p).mpr hp) (A '' O) hf).trans
    (even_orbit_image_iff D E φ A hc hφ r)

theorem orbit_after_killing_center {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M) (hc : ExpCompatible D E φ A.toLieHom.toLinearMap)
    [IsTopologicalGroup G] [PreconnectedSpace G] [T2Space G] [IsTopologicalGroup H]
    [PreconnectedSpace H] [T2Space H] {p : L} (hp : PrincipalGenerators p) {O : Set L} {h e f : L}
    (r : Represents D O h e f) (hf : φ.ker = Subgroup.center G) :
    AnalyticOrbit E (A p) (A '' O) ↔ EvenOrbit D O := by
  have hφ : Function.Surjective φ :=
    compatible_surjective D E φ A.toLieHom.toLinearMap hc A.surjective
  have hs : SemisimpleElement h := neutral_span r.1
  rw [orbit_image_iff D E φ A hc hφ hp r, hf]
  exact (defect_central_iff D hp hs).trans (even_orbit_spec D r).symm

theorem orbit_kernel_intersection {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M) (hc : ExpCompatible D E φ A.toLieHom.toLinearMap)
    [IsTopologicalGroup G] [PreconnectedSpace G] [T2Space G] [IsTopologicalGroup H]
    [PreconnectedSpace H] [T2Space H] {p : L} (hp : PrincipalGenerators p) {O : Set L} {h e f : L}
    (r : Represents D O h e f) (hi : Disjoint (defectGroup D p h) φ.ker) :
    AnalyticOrbit E (A p) (A '' O) ↔ AnalyticOrbit D p O := by
  have hf : Function.Surjective φ :=
    compatible_surjective D E φ A.toLieHom.toLinearMap hc A.surjective
  have hs : SemisimpleElement h := neutral_span r.1
  rw [orbit_image_iff D E φ A hc hf hp r, analytic_orbit_spec D hp r,
    ← defect_bot_criterion D p hs]
  change killsDefect D φ.ker p h ↔ defectGroup D p h = ⊥
  rw [← defect_le_iff D φ.ker p h]
  constructor
  · intro hle
    exact (inf_eq_left.mpr hle).symm.trans (disjoint_iff.mp hi)
  · intro heq
    rw [heq]
    exact bot_le

theorem orbit_monotone_comparison {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M) (hc : ExpCompatible D E φ A.toLieHom.toLinearMap)
    [IsTopologicalGroup H] [PreconnectedSpace H] [T2Space H] {p : L} (hp : PrincipalGenerators p)
    {O : Set L} {h e f : L} (r : Represents D O h e f) (ψ : G →* H) (B : L ≃ₗ⁅ℂ⁆ M)
    (hk : ExpCompatible D E ψ B.toLieHom.toLinearMap) (hker : φ.ker ≤ ψ.ker)
    (hO : AnalyticOrbit E (A p) (A '' O)) :
    AnalyticOrbit E (B p) (B '' O) := by
  have hφ : Function.Surjective φ :=
    compatible_surjective D E φ A.toLieHom.toLinearMap hc A.surjective
  have hψ : Function.Surjective ψ :=
    compatible_surjective D E ψ B.toLieHom.toLinearMap hk B.surjective
  exact (orbit_image_iff D E ψ B hk hψ hp r).mpr
    (hker ((orbit_image_iff D E φ A hc hφ hp r).mp hO))

theorem orbit_natural_obstruction {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L ≃ₗ⁅ℂ⁆ M) (hc : ExpCompatible D E φ A.toLieHom.toLinearMap)
    [IsTopologicalGroup G] [PreconnectedSpace G] [T2Space G] [IsTopologicalGroup H]
    [PreconnectedSpace H] [T2Space H] {p : L} (hp : PrincipalGenerators p) {O : Set L} {h e f : L}
    (r : Represents D O h e f) (ha : AnalyticOrbit E (A p) (A '' O)) (hb : ¬ AnalyticOrbit D p O) :
    ∃ z ∈ φ.ker, z ≠ 1 ∧ z ∈ Subgroup.center G := by
  have hsurj : Function.Surjective φ :=
    compatible_surjective D E φ A.toLieHom.toLinearMap hc A.surjective
  have hz : neutralDefect D p h ∈ φ.ker :=
    (orbit_image_iff D E φ A hc hsurj hp r).mp ha
  refine ⟨neutralDefect D p h, hz, ?_, ?_⟩
  · intro h1
    apply hb
    apply (analytic_orbit_spec D hp r).mpr
    apply (analytic_equation D p (neutral_span r.1)).mpr
    exact mul_inv_eq_one.mp (show neutralExp D h * (neutralExp D p)⁻¹ = 1 from h1)
  · exact compatible_kernel_central D E φ A.toLieHom.toLinearMap hc A.injective hz

end BMSZ.Counting.Analytic
