import CombUnipotent.Analytic.GradingEquivalence
import CombUnipotent.Analytic.AdjointComparison
import CombUnipotent.Analytic.TripleComparison
import CombUnipotent.Analytic.DefectComparison
import CombUnipotent.Analytic.AdLines
import CombUnipotent.Analytic.ObstructionGroup

/-! # Recovering the center and its preimage from the differential -/

noncomputable section

namespace BMSZ.Counting.Analytic
open LieModule Module Filter Topology
open scoped Real

theorem compatible_kernel_central {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L →ₗ[ℂ] M) (hc : ExpCompatible D E φ A) [IsTopologicalGroup G]
    [PreconnectedSpace G] (hi : Function.Injective A) :
    φ.ker ≤ Subgroup.center G := by
  intro k hk
  apply kernel_center D
  apply LinearEquiv.ext
  intro x
  exact kernel_line_fixed D E φ A hc hi hk x

theorem compatible_center_preimage {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L →ₗ[ℂ] M) (hc : ExpCompatible D E φ A) [IsTopologicalGroup G]
    [PreconnectedSpace G] (hi : Function.Injective A) {k : G} (hz : φ k ∈ Subgroup.center H) :
    k ∈ Subgroup.center G := by
  apply kernel_center D
  apply LinearEquiv.ext
  intro x
  apply hi
  rw [intertwines_adjoint D E φ A hc, adjoint_center E hz]
  rfl

theorem compatible_map_center {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) [IsTopologicalGroup H] [PreconnectedSpace H]
    (ha : Function.Surjective A) {k : G} (hk : k ∈ Subgroup.center G) :
    φ k ∈ Subgroup.center H := by
  apply kernel_center E
  apply LinearEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := ha y
  rw [← intertwines_adjoint D E φ A hc k x, adjoint_center D hk]
  rfl

theorem compatible_centerless {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) [IsTopologicalGroup G] [PreconnectedSpace G]
    (hi : Function.Injective A) (hz : Subgroup.center G = ⊥) :
    Function.Injective φ := by
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro k hk
  have hcenter : k ∈ Subgroup.center G := by
    apply kernel_center D
    ext x
    simpa using kernel_line_fixed D E φ A hc hi hk x
  rw [hz] at hcenter
  exact hcenter

theorem adjoint_kernel_comap {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hi : Function.Injective A) (hs : Function.Surjective A) :
    Subgroup.comap φ E.adj.ker = D.adj.ker := by
  ext k
  change E.adj (φ k) = 1 ↔ D.adj k = 1
  constructor
  · intro h
    apply LinearEquiv.ext
    intro x
    apply hi
    simp [intertwines_adjoint D E φ A hc, h]
  · intro h
    apply LinearEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := hs y
    simp [← intertwines_adjoint D E φ A hc k x, h]

theorem exp_centralizer_equiv {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hi : Function.Injective A) (k : G) (x : L) :
    (∀ᶠ z : ℂ in 𝓝 (0 : ℂ), Commute (φ k) (E.exp (z • A x))) ↔ ∀ᶠ z : ℂ in 𝓝 (0 : ℂ), Commute k (D.exp (z • x)) := by
  rw [exp_commute_lines E (φ k) (A x), exp_commute_lines D k x,
    ← intertwines_adjoint D E φ A hc k x, hi.eq_iff]

theorem line_kernel_reflection {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) (hi : Function.Injective A) (x : L) :
    (∀ᶠ z : ℂ in 𝓝 (0 : ℂ), D.exp (z • x) ∈ φ.ker) ↔ x = 0 := by
  rw [← compatible_kernel_lines D E φ A hc x]
  constructor
  · intro h
    apply hi
    simpa using h
  · rintro rfl
    exact map_zero A

theorem compatible_center_lines {G : Type*} [Group G] [TopologicalSpace G] {L : Type*} [ComplexLie L]
    [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H] [TopologicalSpace H] {M : Type*}
    [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M) (φ : G →* H) (A : L →ₗ[ℂ] M)
    (hc : ExpCompatible D E φ A) [IsTopologicalGroup H] [PreconnectedSpace H]
    (ha : Function.Surjective A) {x : L} (hx : ∀ k : G, D.adj k x = x) (z : ℂ) :
    E.exp (z • A x) ∈ Subgroup.center H := by
  refine (exp_center_lines E (A x)).mpr ?_ z
  intro h
  obtain ⟨k, rfl⟩ := compatible_surjective D E φ A hc ha h
  rw [← intertwines_adjoint D E φ A hc k x, hx k]

end BMSZ.Counting.Analytic
