import CombUnipotent.LeviExtension.RegularCoordinate
import CombUnipotent.LeviExtension.GeometricConjugationRegular
import CombUnipotent.LeviExtension.BaseInvariant

/-! # Regularity and stabilizer constancy give orbit-algebra membership -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.CompactBase
open Module
open scoped TensorProduct

open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC
open ClassicalSpace ClassicalSpace.PolarOrbit Effective
open Analysis.SectionTen.Moment OrbitFibre OrbitFibre.Regular

variable {G V Ω : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} (s : Cover G Q)
    [Field Ω] [Algebra ℂ Ω]

/-- Regularity and stabilizer constancy give orbit-algebra membership. -/
theorem geometric_grading_entry (hs : ClassicalCover s) (a : End ℂ V)
    (ha : ∀ x, Q.J (a x) = a (Q.J x)) (l : Dual ℂ (End ℂ V)) :
    (fun g : G ↦ l ((s.rep g).conj a)) ∈ orbitAlgebra s a := by
  refine (stabilizer_invariants hs a ha
    (fun g : G ↦ l ((s.rep g).conj a))).mpr ⟨?_, ?_⟩
  · simpa using regular_coordinate (geometric_conjugation_regular s a) l
  · intro g h hfix
    have hfix' : fixes s a (g⁻¹ * (g * h)) := by
      simpa [← mul_assoc] using hfix
    have hl := congrArg l ((orbit_fibre s a g (g * h)).mpr hfix')
    first
    | exact hl
    | exact hl.symm

end BMSZ.Theory.LeviExtension.CompactBase
