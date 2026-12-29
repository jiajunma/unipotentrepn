import CombUnipotent.Homogeneous.AlgebraicBundle
import CombUnipotent.Homogeneous.MatrixQuotient

/-! # Algebraic bundles on the actual classical orbits -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable [FiniteDimensional ℂ V] (O : OrbitRanks V xs)

theorem classical_family (hs : AC.ClassicalCover s) :
    OrbitFamily (Stabilizer.groupAt s O) (Stabilizer.coordinates s) (cosetRing s O) :=
  fun i ↦ classical_quotient O i hs

abbrev ClassicalBundle (s : Cover G C) :=
  Bundle (Stabilizer.groupAt s O) (Stabilizer.coordinates s) (cosetRing s O)

theorem classical_bundle_exists (hs : AC.ClassicalCover s)
    (A : Stabilizer.Entry (Stabilizer.groupAt s O) (Stabilizer.coordinates s)) :
    ∃ E : ClassicalBundle O s, E.fibre (classical_family O hs) = A :=
  bundle_exists (classical_family O hs) A

theorem classical_bundle_action (hs : AC.ClassicalCover s)
    (A : Stabilizer.Entry (Stabilizer.groupAt s O) (Stabilizer.coordinates s))
    (u : Stabilizer.groupAt s O A.base) :
    (associatedBundle (classical_family O hs) A).action.act u.val
      (origin (Stabilizer.groupAt s O A.base)) = A.action u :=
  associated_action _ _ _

end BMSZ.Homogeneous
