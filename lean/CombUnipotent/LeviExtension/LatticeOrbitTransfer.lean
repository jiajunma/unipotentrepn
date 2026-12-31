import CombUnipotent.LeviExtension.LatticeOrbitValue
import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.RegularFiniteValues

/-! # Pointwise evaluation transfers the chosen scalar -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {G S U R : Type} [Group G] [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [CommRing R] [Algebra ℂ R]
    {A : Subalgebra ℂ (G → ℂ)} {B : Subalgebra ℂ (G → S)}
    (F : Submodule A (G → U)) (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F)
    (γ : R →ₐ[ℂ] B)

/-- Pointwise evaluation transfers the chosen scalar. -/
theorem lattice_orbit_transfer
    (D : G → End ℂ ↥F)
    (hD : ∀ g : G, ∀ x : ↥F, ∀ k : G, (D g x).val k = x.val (g * k))
    (hc : ∀ g : G, ∀ a : R, ∃ b : R, ∀ k : G, (γ a).val (g * k) = (γ b).val k) :
    letI : Module B ↥F := stableFunctionModule B F h;
    letI : Module R ↥F := Module.compHom ↥F γ.toRingHom;
    ∀ g : G, ∀ a : R, ∃ b : R, ∀ x : ↥F, D g (a • x) = b • D g x := by
  letI : Module B ↥F := stableFunctionModule B F h
  letI : Module R ↥F := Module.compHom ↥F γ.toRingHom
  have hact (r : R) (z : ↥F) (k : G) :
      (r • z : ↥F).val k = (γ r).val k • z.val k := by
    exact lattice_orbit_value (F := F) (h := h) (γ := γ) r z k
  intro g a
  obtain ⟨b, hb⟩ := hc g a
  refine ⟨b, fun x => ?_⟩
  apply Subtype.ext
  funext k
  calc
    (D g (a • x)).val k = (a • x : ↥F).val (g * k) := hD g (a • x) k
    _ = (γ a).val (g * k) • x.val (g * k) := hact a x (g * k)
    _ = (γ b).val k • x.val (g * k) := by rw [hb k]
    _ = (γ b).val k • (D g x).val k := by rw [hD g x k]
    _ = (b • D g x).val k := (hact b (D g x) k).symm

end BMSZ.Theory.LeviExtension.Effective
