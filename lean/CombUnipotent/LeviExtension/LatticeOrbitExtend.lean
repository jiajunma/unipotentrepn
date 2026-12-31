import CombUnipotent.LeviExtension.LatticeOrbitScalar
import CombUnipotent.LeviExtension.LatticeOrbitTransfer
import CombUnipotent.LeviExtension.LatticeHullFormula
import CombUnipotent.LeviExtension.StableFunctionModule
import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.LatticeParameterModule

/-! # Extend a localized lattice to a D-stable lattice -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module

variable {G S U R : Type} [Group G] [CommRing S] [Algebra ℂ S]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    [CommRing R] [Algebra ℂ R]
    {A : Subalgebra ℂ (G → ℂ)} {B : Subalgebra ℂ (G → S)}
    (F : Submodule A (G → U)) (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F)
    (γ : R →ₐ[ℂ] B)

/-- Extend a localized lattice to a D-stable lattice. -/
theorem lattice_orbit_extend {D : G → End ℂ ↥F}
    (hD : ∀ g : G, ∀ x : ↥F, ∀ k : G, (D g x).val k = x.val (g * k))
    (hc : ∀ g : G, ∀ a : R, ∃ b : R, ∀ k : G, (γ a).val (g * k) = (γ b).val k)
    (hf : ∀ x : ↥F, Module.Finite ℂ (Submodule.span ℂ (Set.range fun g : G ↦ D g x)))
    (h₁ : ∀ x : ↥F, D 1 x = x)
    (hmul : ∀ g h : G, ∀ x : ↥F, D g (D h x) = D (h * g) x)
    (t : R) :
    letI : Module B ↥F := stableFunctionModule B F h
    letI : Module R ↥F := Module.compHom ↥F γ.toRingHom
    ∀ P : Submodule R ↥F, Module.Finite R ↥P →
      IsLocalizedModule (Submonoid.powers t) P.subtype →
      ∃ L : Submodule R ↥F, P ≤ L ∧ Module.Finite R ↥L ∧
        IsLocalizedModule (Submonoid.powers t) L.subtype ∧
        ∀ g : G, ∀ x ∈ L, D g x ∈ L := by
  letI : Module B ↥F := stableFunctionModule B F h
  letI : Module R ↥F := Module.compHom ↥F γ.toRingHom
  intro P hP hl
  refine lattice_hull_formula (A := R) (M := ↥F) (G := G) (P := P)
    (t := t) (D := D) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact lattice_orbit_scalar F h γ
  · exact hf
  · exact lattice_orbit_transfer F h γ D hD hc
  · exact h₁
  · exact hmul
  · exact hP
  · exact hl

end BMSZ.Theory.LeviExtension.Effective
