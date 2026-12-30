import CombUnipotent.LeviExtension.StableGradingMap
import CombUnipotent.LeviExtension.OrbitGradingOperator

/-! # The grading point identity follows by specializing the stable grading map -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module BMSZ.Orbit BMSZ.Orbit.Isotropic
open BMSZ.AC ClassicalSpace ClassicalSpace.PolarOrbit Effective

open Analysis.SectionTen.Moment
open scoped TensorProduct
variable {V G S U Ω : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Group G] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)

/-- The grading point identity follows by specializing the stable grading map. -/
theorem section_grading_identity (B : Subalgebra ℂ (G → S))
    (F : Submodule (orbitAlgebra s (grading hE)) (G → U))
    (h : ∀ b : B, ∀ x ∈ F, b.val • x ∈ F) (i : V × V) (b : B)
    (hb : ∀ g : G, b.val g = read (orbitGradingLinear Q i) ((1 : S) ⊗ₜ[ℂ] (s.rep g).conj (grading hE))) :
    letI : Module B ↥F := stableFunctionModule B F h;
    letI : IsScalarTower ℂ B ↥F := stable_function_tower B F h;
    letI : Module B (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω B ↥F;
    ∀ x : Ω ⊗[ℂ] ↥F, b • x - read (orbitGradingLinear Q i) ((1 : Ω) ⊗ₜ[ℂ] grading hE) • x =
      ((Algebra.lsmul ℂ ℂ ↥F (orbitPointEntry s (grading hE) i)).baseChange Ω) x := by
  letI : Module B ↥F := stableFunctionModule B F h
  letI : IsScalarTower ℂ B ↥F := stable_function_tower B F h
  letI : Module B (Ω ⊗[ℂ] ↥F) := actionExtensionModule Ω B ↥F
  let c : ℂ := orbitGradingLinear Q i (grading hE)
  let r : orbitAlgebra s (grading hE) := orbitPointEntry s (grading hE) i
  have hr : ∀ (g : G) (n : U), b.val g • n - c • n = r.val g • n := by
    intro g n
    rw [hb g]
    exact orbit_grading_operator (S := S) s (grading hE) i g n
  intro x
  have H := stable_grading_map (Ω := Ω) B F h b c r hr x
  rw [orbit_grading_pure (Q := Q) (S := Ω) (grading hE) i]
  exact H

end BMSZ.Theory.LeviExtension.CompactBase
