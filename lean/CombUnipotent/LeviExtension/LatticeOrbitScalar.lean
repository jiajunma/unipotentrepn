import CombUnipotent.LeviExtension.LatticeOrbitValue
import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.RegularFiniteValues

/-! # Complex scalars factor through R -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {G S U R : Type} [Group G] [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [CommRing R] [Algebra ℂ R]
    {A : Subalgebra ℂ (G → ℂ)} {B : Subalgebra ℂ (G → S)}
    (F : Submodule A (G → U)) (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F)
    (γ : R →ₐ[ℂ] B)

/-- Complex scalars factor through R. -/
theorem lattice_orbit_scalar :
    letI : Module B ↥F := stableFunctionModule B F h
    letI : Module R ↥F := Module.compHom ↥F γ.toRingHom
    ∀ c : ℂ, ∃ a : R, ∀ x : ↥F, c • x = a • x := by
  letI : Module B ↥F := stableFunctionModule B F h
  letI : Module R ↥F := Module.compHom ↥F γ.toRingHom
  intro c
  refine ⟨algebraMap ℂ R c, fun x => ?_⟩
  apply Subtype.ext
  funext g
  rw [lattice_orbit_value F h γ (algebraMap ℂ R c) x g]
  change c • x.val g = (γ (algebraMap ℂ R c)).val g • x.val g
  rw [γ.commutes c]
  simpa using (algebraMap_smul S c (x.val g)).symm

end BMSZ.Theory.LeviExtension.Effective
