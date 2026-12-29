import CombUnipotent.Homogeneous.ActualGenerators
import CombUnipotent.Homogeneous.DualCoordinates
import CombUnipotent.Homogeneous.Classical

/-! # The two coefficient systems for the classical orbit families -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open scoped Classical Fibres

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
  {C : ClassicalSpace V} {s : Cover G C} {xs : DualPart}

variable [FiniteDimensional ℂ V]

variable {W H : Type} [AddCommGroup W] [Module ℂ W] [Group H] [FiniteDimensional ℂ W]
  {P : ClassicalSpace W} {t : Cover H P} {ys : DualPart}
open scoped TensorProduct

/-- The generators of this group are bundles over actual classical orbits. -/
abbrev orbitBundles (s : Cover G C) (xs : DualPart) :=
  algebraic (Stabilizer.groupAt s (orbitRanks C xs)) (Stabilizer.coordinates s)
    (cosetRing s (orbitRanks C xs))

abbrev onOrbit (s : Cover G C) (xs : DualPart) := ClassicalBundle (orbitRanks C xs) s

def classicalOrder (hs : AC.ClassicalCover s) (xs : DualPart) :
    (orbitBundles s xs).K ≃+o AC.KGroup s xs :=
  fibreOrder (classical_family _ hs)

theorem classicalOrder_bundle (hs : AC.ClassicalCover s) (E : onOrbit s xs) :
    classicalOrder hs xs ((orbitBundles s xs).bundle E) =
      (Stabilizer.full s (orbitRanks C xs)).bundle (E.fibre (classical_family _ hs)) :=
  fibreOrder_apply _ E

theorem classicalOrder_inverse (hs : AC.ClassicalCover s) (A : AC.Generator s xs) :
    (classicalOrder hs xs).symm ((Stabilizer.full s (orbitRanks C xs)).bundle A) =
      (orbitBundles s xs).bundle (associatedBundle (classical_family _ hs) A) :=
  fibreOrder_symm _ A

theorem classicalOrder_rank (hs : AC.ClassicalCover s) (x : (orbitBundles s xs).K) :
    (Stabilizer.full s (orbitRanks C xs)).weak (classicalOrder hs xs x) =
      (orbitBundles s xs).weak x :=
  fibreOrder_rank (classical_family _ hs) x

def classicalComplex (hs : AC.ClassicalCover s) (xs : DualPart) :
    Classes (orbitBundles s xs) ≃ₗ[ℂ] Classes (Stabilizer.full s (orbitRanks C xs)) :=
  fibreComplex (classical_family _ hs)

theorem classicalComplex_bundle (hs : AC.ClassicalCover s) (E : onOrbit s xs) :
    classicalComplex hs xs (pureBundle (orbitBundles s xs) E) =
      pureBundle (Stabilizer.full s (orbitRanks C xs)) (E.fibre (classical_family _ hs)) := by
  apply (fibreComplex_tmul (classical_family _ hs) _ _).trans
  exact congrArg (fun a ↦ (1 : ℂ) ⊗ₜ[ℤ] a) (classicalOrder_bundle hs E)

theorem classicalComplex_order (hs : AC.ClassicalCover s) (x y : Classes (orbitBundles s xs)) :
    (classOrder (Stabilizer.full s (orbitRanks C xs))).le
      (classicalComplex hs xs x) (classicalComplex hs xs y) ↔ (classOrder (orbitBundles s xs)).le x y :=
  fibreComplex_order (classical_family _ hs) x y

end BMSZ.Homogeneous
