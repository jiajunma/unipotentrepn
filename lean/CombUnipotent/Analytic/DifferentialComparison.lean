import CombUnipotent.Analytic.IntegralImages
import CombUnipotent.Analytic.DefectTests
import CombUnipotent.Analytic.ComparisonCenter
import CombUnipotent.Analytic.ComparisonOrbits
import CombUnipotent.Analytic.Derivatives
import CombUnipotent.Analytic.PrincipalWitness

/-! # Bracket preservation and the induced maps on the center and stabilizers -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem compatible_bracket {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (x v : L) :
    A ⁅x, v⁆ = ⁅A x, A v⁆ := by
  have hd := adjoint_curve_deriv D x v (0 : ℂ)
  have he := adjoint_curve_deriv E (A x) (A v) (0 : ℂ)
  simp only [zero_smul, D.exp_zero, map_one] at hd
  simp only [zero_smul, E.exp_zero, map_one] at he
  change HasDerivAt (fun t : ℂ => D.adj (D.exp (t • x)) v) ⁅x, v⁆ 0 at hd
  change HasDerivAt (fun t : ℂ => E.adj (E.exp (t • A x)) (A v)) ⁅A x, A v⁆ 0 at he
  let B := A.toContinuousLinearMap
  have ha := B.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hd
  change HasDerivAt (fun t : ℂ => A (D.adj (D.exp (t • x)) v)) (A ⁅x, v⁆) 0 at ha
  have hf : (fun t : ℂ => A (D.adj (D.exp (t • x)) v)) =
      (fun t : ℂ => E.adj (E.exp (t • A x)) (A v)) := by
    funext t
    rw [intertwines_adjoint D E φ A hc, hc, map_smul]
  rw [hf] at ha
  exact ha.unique he

theorem compatible_one_iff {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) [IsTopologicalGroup G] [PreconnectedSpace G] :
    φ = 1 ↔ A = 0 := by
  constructor
  · intro h
    apply LinearMap.ext
    intro x
    apply (compatible_kernel_lines D E φ A hc x).mpr
    apply Filter.Eventually.of_forall
    intro z
    simp [MonoidHom.mem_ker, h]
  · exact compatible_zero D E φ A hc

theorem comparison_center_comap {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) [IsTopologicalGroup G] [PreconnectedSpace G] [IsTopologicalGroup H]
    [PreconnectedSpace H] (ha : Function.Bijective A) :
    Subgroup.comap φ (Subgroup.center H) = Subgroup.center G := by
  rw [← kernel_eq_center E, ← kernel_eq_center D]
  exact adjoint_kernel_comap D E φ A hc ha.1 ha.2

theorem comparison_center_map {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) [IsTopologicalGroup G] [PreconnectedSpace G] [IsTopologicalGroup H]
    [PreconnectedSpace H] (ha : Function.Bijective A) :
    (Subgroup.center G).map φ = Subgroup.center H := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact compatible_map_center D E φ A hc ha.2 hx
  · intro y hy
    obtain ⟨x, rfl⟩ := compatible_surjective D E φ A hc ha.2 y
    exact ⟨x, compatible_center_preimage D E φ A hc ha.1 hy, rfl⟩

theorem kernel_faithful_target {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) [IsTopologicalGroup G] [PreconnectedSpace G]
    (ha : Function.Bijective A) (hin : Function.Injective E.adj) :
    φ.ker = Subgroup.center G := by
  apply le_antisymm (compatible_kernel_central D E φ A hc ha.1)
  intro k hk
  have h : k ∈ D.adj.ker := adjoint_center D hk
  rw [← adjoint_kernel_comap D E φ A hc ha.1 ha.2] at h
  change E.adj (φ k) = 1 at h
  change φ k = 1
  exact hin (h.trans (map_one E.adj).symm)

theorem stabilizer_comparison {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hi : Function.Injective A) (x : L) :
    {g : G | D.adj g x = x} = φ ⁻¹' {k : H | E.adj k (A x) = A x} := by
  ext g
  change D.adj g x = x ↔ E.adj (φ g) (A x) = A x
  rw [← intertwines_adjoint D E φ A hc g x, hi.eq_iff]

theorem orbit_full_preimage {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hf : Function.Surjective φ) (hi : Function.Injective A) (x : L) :
    A ⁻¹' adjointOrbit E (A x) = adjointOrbit D x := by
  rw [← orbit_image_surjective D E φ A hc hf x]
  exact Set.preimage_image_eq _ hi

end BMSZ.Counting.Analytic
