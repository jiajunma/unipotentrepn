import CombUnipotent.LeviExtension.LaurentOrbitCoefficient

/-! # Action of the translated grading on unit sections -/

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

/-- Action of the translated grading on unit sections. -/
def laurentOrbitOperator (hs : ClassicalCover s)
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (l : Coordinate V) : End ℂ ↥F :=
  Algebra.lsmul ℂ ℂ ↥F (laurentOrbitCoefficient hE s hs l)

end BMSZ.Theory.LeviExtension.Effective
