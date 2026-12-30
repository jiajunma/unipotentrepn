import CombUnipotent.LeviExtension.LaurentOrbitOperator
import CombUnipotent.LeviExtension.EffectiveUnit
import CombUnipotent.LeviExtension.SectionCoefficientAction

/-! # Unit symbol action with the translated grading subtracted -/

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

attribute [local instance] coeffModule

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Unit symbol action with the translated grading subtracted. -/
def laurentMiddleOperator (hs : ClassicalCover s)
    (F : Submodule (orbitAlgebra s (grading hE)) (G → N))
    (hu : ∀ b : unitRing hE s N, ∀ x ∈ F, b.val • x ∈ F)
    (l : Coordinate V) : End ℂ ↥F :=
  let U : End ℂ ↥F := sectionCoefficientAction (unitSymbol hE s N) 1 1 F hu (some l)
  let A : End ℂ ↥F := laurentOrbitOperator hE s hs F l
  let diff {Y : Type} [AddCommGroup Y] [Module ℂ Y] (u a : End ℂ Y) := u - a
  diff (Y := ↥F) U A

end BMSZ.Theory.LeviExtension.Effective
