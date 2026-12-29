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

theorem generators_equiv {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M] (A : L ≃ₗ⁅ℂ⁆ M)
    (p : L) :
    PrincipalGenerators (A p) ↔ PrincipalGenerators p := by
  constructor
  · intro h
    have h' := map_generators A.symm.toLieHom A.symm.surjective h
    change PrincipalGenerators (A.symm (A p)) at h'
    rw [A.symm_apply_apply] at h'
    exact h'
  · intro h
    exact map_generators A.toLieHom A.surjective h

theorem minimal_centralizer_equiv {L : Type*} [ComplexLie L] {M : Type*} [ComplexLie M]
    (A : L ≃ₗ⁅ℂ⁆ M) (x : L) :
    MinimalCentralizer (A x) ↔ MinimalCentralizer x := by
  constructor
  · intro hx
    exact pull_minimal_rank A.toLieHom (x := x) hx (fun y => fix_equiv_dim A y)
  · intro hx
    refine pull_minimal_rank A.symm.toLieHom (x := A x) ?_ (fun y => fix_equiv_dim A.symm y)
    change MinimalCentralizer (A.symm (A x))
    rw [A.symm_apply_apply]
    exact hx

theorem minimal_centralizer_orbit {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {x y : L} (hy : y ∈ adjointOrbit D x)
    (hx : MinimalCentralizer x) :
    MinimalCentralizer y := by
  rcases hy with ⟨k, rfl⟩
  let B : L ≃ₗ⁅ℂ⁆ L :=
    { D.adj k with map_lie' := fun {a b} => D.bracket k a b }
  intro h e f hef
  have hdim : finrank ℂ (lieFix (D.adj k x)) = finrank ℂ (lieFix x) :=
    fix_equiv_dim B x
  rw [hdim]
  exact hx h e f hef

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

theorem orbit_membership_reflect {G : Type*} [Group G] [TopologicalSpace G] {L : Type*}
    [ComplexLie L] [FiniteDimensional ℂ L] (D : ExpData G L) {H : Type*} [Group H]
    [TopologicalSpace H] {M : Type*} [ComplexLie M] [FiniteDimensional ℂ M] (E : ExpData H M)
    (φ : G →* H) (A : L →ₗ[ℂ] M) (hc : ExpCompatible D E φ A) (hf : Function.Surjective φ)
    (hi : Function.Injective A) {x y : L} (hy : A y ∈ adjointOrbit E (A x)) :
    y ∈ adjointOrbit D x := by
  rcases hy with ⟨g, hg⟩
  rcases hf g with ⟨k, hk⟩
  refine ⟨k, hi ?_⟩
  rw [intertwines_adjoint D E φ A hc k x, hk]
  exact hg

end BMSZ.Counting.Analytic
