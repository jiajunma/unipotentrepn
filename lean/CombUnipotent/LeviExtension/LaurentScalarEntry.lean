import CombUnipotent.LeviExtension.WittBase
import CombUnipotent.LeviExtension.StableCoefficientOrbit
import CombUnipotent.LeviExtension.StableUnitTranslate

/-! # The grading coefficient is a Levi-invariant cover-ring function -/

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

open LaurentPolynomial

/-- The grading coefficient is a Levi-invariant cover-ring function. -/
theorem laurent_scalar_entry (hs : ClassicalCover s) (l : Coordinate V) :
    (fun g ↦ l ((s.rep g).conj (grading hE))) ∈ orbitAlgebra s (grading hE) := by
  refine (levi_invariants hE (s := s) hs _).mpr ?_
  constructor
  · exact stable_coefficient_orbit s l (grading hE)
  · intro k h hh
    exact (stable_unit_translate hE (s := s) (H := levi s E) le_rfl k ⟨h, hh⟩ l).1

end BMSZ.Theory.LeviExtension.Effective
