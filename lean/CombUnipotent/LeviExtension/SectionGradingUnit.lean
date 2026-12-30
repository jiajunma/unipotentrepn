import CombUnipotent.LeviExtension.SectionGradingIdentity
import CombUnipotent.LeviExtension.WittUnitRelations
import CombUnipotent.LeviExtension.SectionFibreRelations
import CombUnipotent.LeviExtension.ActionExtensionTower

/-! # Unit grading entries lie in the section fibre relations -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Field Ω] [Algebra ℂ Ω]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)
    {N : Type} [AddCommGroup N] [Module ℂ N] [Module (Poly (middle Q E)) N]
    [IsScalarTower ℂ (Poly (middle Q E)) N]
    {H : Subgroup G}

attribute [local instance] coeffModule

/-- Unit grading entries lie in the section fibre relations. -/
theorem section_grading_unit
    (hs : Mixed.OnSlice hE.adapted.space N)
    (hn : ∀ y ∈ Symbols.support hE.adapted.space N, IsNilpotent y)
    (y : Ω ⊗[ℂ] End ℂ (middle Q E))
    (hy : IsNilpotent y)
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (h : ∀ b : unitRing hE s N, ∀ x ∈ F, b.val • x ∈ F)
    (i : V × V)
    (x : Ω ⊗[ℂ] ↥F) :
    letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N := (Module.isTorsionBySet_annihilator _ _).isScalarTower
    ((Algebra.lsmul ℂ ℂ ↥F (orbitPointEntry s (grading hE) i)).baseChange Ω) x ∈
      sectionFibreRelations (unitSymbol hE s N) 1 1 F h
        (((1 : Ω) ⊗ₜ[ℂ] grading hE) + ((middleLift hE).lTensor Ω y)) 1 := by
  letI : IsScalarTower ℂ (coeff (Poly (middle Q E)) N) N :=
    (Module.isTorsionBySet_annihilator _ _).isScalarTower
  letI : Module (unitRing hE s N) ↥F :=
    stableFunctionModule (unitRing hE s N) F h
  letI := stable_function_tower (unitRing hE s N) F h
  letI : Module (unitRing hE s N) (Ω ⊗[ℂ] ↥F) :=
    actionExtensionModule Ω (unitRing hE s N) ↥F
  letI := action_extension_tower Ω (unitRing hE s N) ↥F
  let b_i : unitRing hE s N :=
    gradingCoefficient hE s hs hn (projection _ N) (projection_zero _ N)
      (c := 1) (d := 1) (one_mul _) (orbitGradingLinear Q i)
  have hb : ∀ g : G, b_i.val g =
      read (orbitGradingLinear Q i)
        ((1 : coeff (Poly (middle Q E)) N) ⊗ₜ[ℂ] (s.rep g).conj (grading hE)) := by
    intro g
    rfl
  have hsi :=
    (CompactBase.section_grading_identity (Ω := Ω) hE s
      (unitRing hE s N) F h i b_i hb) x
  have hw := witt_unit_relations hE s hs hn y hy
    (Ω ⊗[ℂ] ↥F) (orbitGradingLinear Q i) x
  rw [← hsi]
  exact hw

end BMSZ.Theory.LeviExtension.Effective
