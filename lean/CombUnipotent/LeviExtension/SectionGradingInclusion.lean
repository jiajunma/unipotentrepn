import CombUnipotent.LeviExtension.SectionGradingIdentity
import CombUnipotent.LeviExtension.WittSpecializeGrading
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.ActionExtensionTower

/-! # The base-changed orbit point entry lies in the section fibre relations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V S Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [CommRing S] [Algebra ℂ S] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {U : Type} [AddCommGroup U] [Module ℂ U] [Module S U] [IsScalarTower ℂ S U]

/-- The base-changed orbit point entry lies in the section fibre relations. -/
theorem section_grading_inclusion
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (φ : Poly (middle Q E) →ₐ[ℂ] S)
    (hφ : ∀ p ∈ Module.annihilator (Poly (middle Q E)) N, φ p = 0)
    {c d : S} {c₀ d₀ : Ω} (hc : d*c = 1) (hc₀ : d₀*c₀ = 1)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E)) (hy : IsNilpotent y)
    (F : Submodule (orbitAlgebra s (grading hE)) (G → U))
    (h : ∀ b : target (wittSymbol hE s φ c) c d, ∀ x ∈ F, b.val • x ∈ F)
    (i : V × V) (x : Ω ⊗[ℂ] ↥F) :
    ((Algebra.lsmul ℂ ℂ ↥F (orbitPointEntry s (grading hE) i)).baseChange Ω) x ∈
      sectionFibreRelations (wittSymbol hE s φ c) c d F h
        (c₀ • ((1 : Ω) ⊗ₜ[ℂ] grading hE) + (middleLift hE).lTensor Ω y) c₀ := by
  let B : Subalgebra ℂ (G → S) := target (wittSymbol hE s φ c) c d
  let M : Type := Ω ⊗[ℂ] ↥F
  let l : Coordinate V := orbitGradingLinear Q i
  letI : Module B ↥F := stableFunctionModule B F h
  letI : IsScalarTower ℂ B ↥F := stable_function_tower B F h
  letI : Module B M := actionExtensionModule Ω B ↥F
  letI : IsScalarTower ℂ B M := action_extension_tower Ω B ↥F
  let b : B := gradingCoefficient hE s hs hn φ hφ hc l
  have hb : ∀ g : G, b.val g = read l ((1 : S) ⊗ₜ[ℂ] (s.rep g).conj (grading hE)) := by
    intro g
    rfl
  have heq := section_grading_identity hE s B F h i b hb x
  have hmem := witt_specialize_grading hE s hs hn φ hφ hc hc₀ y hy M l x
  rw [← heq]
  unfold sectionFibreRelations
  exact hmem

end BMSZ.Theory.LeviExtension.Effective
