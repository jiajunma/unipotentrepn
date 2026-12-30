import CombUnipotent.LeviExtension.CovariantInjective
import CombUnipotent.LeviExtension.CovariantSurjective

/-! # The identity fibre of a locally regular covariant module -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

variable {V G U : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [AddCommGroup U] [Module ℂ U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E)
    {s : Cover G Q} {H : Subgroup G}

/-- Evaluation gives the whole fibre, with no multiplicity from the
cover. Its value on a class is independent of the averaged lift. -/
theorem covariant_fibre_equiv (hs : ClassicalCover s) (hl : H ≤ levi s E)
    (hc : levi s E ⊓ s.realCompact ≤ H)
    (ρ : H →* End ℂ U) (hρ : ∀ u, (fun h ↦ ρ h u) ∈ regular (leviRing s H) U) :
    let D (h : H) := ρ h⁻¹
    let F := covariantModule hE hl D
    let m := identityIdeal (orbitAlgebra s (grading hE))
    let X : Type := ↥F
    letI : AddCommGroup X := F.addCommGroup
    letI : Module ℂ X := F.module'
    let K : Submodule ℂ X := (m • (⊤ : Submodule (orbitAlgebra s (grading hE)) F)).restrictScalars ℂ
    ∃ e : (X ⧸ K) ≃ₗ[ℂ] U, ∀ x : F, e (K.mkQ x) = x.val 1 := by
  intro D F m X K
  let : AddCommGroup X := F.addCommGroup
  let : Module ℂ X := F.module'
  have hi (h : H) : Function.Injective (D h) := by
    have hl' : Function.LeftInverse (ρ h) (D h) := by
      intro u
      change ρ h (ρ h⁻¹ u) = _
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
      rfl
    exact hl'.injective
  obtain ⟨e, he, eq⟩ := covariant_injective hE hs hl hc D hi
  have hon : Function.Surjective e := by
    intro u
    obtain ⟨x, hx⟩ := covariant_surjective hE hs hl hc ρ hρ u
    exact ⟨_, (eq x).trans hx⟩
  exact ⟨LinearEquiv.ofBijective e ⟨he, hon⟩, eq⟩

end BMSZ.Theory.LeviExtension.CompactBase
