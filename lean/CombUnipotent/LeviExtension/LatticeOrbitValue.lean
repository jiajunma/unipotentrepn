import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.RegularFiniteValues

/-! # The restricted scalar action evaluates pointwise -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {G S U R : Type} [Group G] [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [CommRing R] [Algebra ℂ R]
    {A : Subalgebra ℂ (G → ℂ)} {B : Subalgebra ℂ (G → S)}
    (F : Submodule A (G → U)) (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F)
    (γ : R →ₐ[ℂ] B)

/-- The restricted scalar action evaluates pointwise. -/
theorem lattice_orbit_value :
    letI : Module B ↥F := stableFunctionModule B F h
    letI : Module R ↥F := Module.compHom ↥F γ.toRingHom
    ∀ (a : R) (x : ↥F) (g : G), (a • x : ↥F).val g = (γ a).val g • x.val g := by
  letI : Module B ↥F := stableFunctionModule B F h
  letI : Module R ↥F := Module.compHom ↥F γ.toRingHom
  intro a x g
  let b : B := γ a
  have hsmul : (a • x : ↥F) = (b • x : ↥F) := by
    apply Subtype.ext
    funext y
    change (γ.toRingHom a).val y • x.val y = b.val y • x.val y
    rfl
  calc
    (a • x : ↥F).val g = (b • x : ↥F).val g :=
      congrArg (fun z : ↥F => z.val g) hsmul
    _ = b.val g • x.val g := by
      change (b.val • x.val) g = b.val g • x.val g
      rfl
    _ = (γ a).val g • x.val g := by
      rfl

end BMSZ.Theory.LeviExtension.Effective
