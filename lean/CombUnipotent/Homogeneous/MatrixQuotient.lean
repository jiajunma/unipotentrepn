import CombUnipotent.Homogeneous.CosetAction
import CombUnipotent.Homogeneous.OrbitAlgebra

/-! # The intrinsic coset coordinates on each classical matrix orbit -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable (s : Cover G C) (O : OrbitRanks V xs) (i : O.points)

/-- Use the actual matrix of each point under the bijection with the orbit. -/
def cosetRing : CoordAlg ℂ (G ⧸ Stabilizer.groupAt s O i) :=
  linearSymbols (K := ℂ) (fun y ↦ (orbitEquiv s O i y).val)

theorem cosetRing_lift : liftRing (cosetRing s O i) QuotientGroup.mk =
    orbitRing s (O.matrix i) := by
  unfold cosetRing linearSymbols
  rw [lift_symbols]
  rfl

variable [FiniteDimensional ℂ V]

theorem cosetRing_finite : Algebra.FiniteType ℂ (cosetRing s O i) :=
  linearSymbols_finite (K := ℂ) _

theorem classical_quotient {s : Cover G C} (hs : AC.ClassicalCover s) :
    QuotientCoords (Stabilizer.groupAt s O i) (cosetRing s O i) (coverRing s) := by
  unfold QuotientCoords
  rw [cosetRing_lift]
  exact classical_orbit O i hs

theorem classical_action {s : Cover G C} (hs : AC.ClassicalCover s)
    (a : cosetRing s O i) (g : G) (y : G ⧸ Stabilizer.groupAt s O i) :
    RegAt (productRing (coverRing s) (cosetRing s O i))
      (fun p : G × (G ⧸ Stabilizer.groupAt s O i) ↦ a.val (p.1 • p.2)) (g,y) :=
  quotient_action (classical_quotient O i hs) _ _ _

end BMSZ.Homogeneous
