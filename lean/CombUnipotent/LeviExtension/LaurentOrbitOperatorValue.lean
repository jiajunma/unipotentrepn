import CombUnipotent.LeviExtension.LaurentScalarEntry
import CombUnipotent.LeviExtension.LaurentOrbitOperator

/-! # Evaluation of the Laurent orbit operator is pointwise scalar multiplication -/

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

/-- Evaluation of the Laurent orbit operator is pointwise scalar multiplication. -/
theorem laurent_orbit_operator_value (F : Submodule (orbitAlgebra s (grading hE)) (G → N)) (hs : ClassicalCover s) (l : Coordinate V) (f : ↥F) (g : G) :
    ((laurentOrbitOperator hE s hs F l) f).val g =
      l ((s.rep g).conj (grading hE)) • f.val g := by
  rfl

end BMSZ.Theory.LeviExtension.Effective
