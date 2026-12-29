import CombUnipotent.AC.SliceDescent
import CombUnipotent.AC.ReesRestriction

/-! # Coordinate and scalar towers of an operator module
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    {R : Type} [Ring R] [Algebra ℂ R] (ι : Affine.RingOf Q →ₐ[ℂ] R)
    (X : ModuleCat.{0} R)

/-- The action of ambient polynomials factors through the slice. -/
def ambient : Poly V →+* R := (ι.comp (Affine.restrict Q)).toRingHom

theorem slice_tower :
    letI := Module.compHom X ι.toRingHom
    letI := Module.compHom X (ambient ι)
    IsScalarTower (Poly V) (Affine.RingOf Q) X := by
  letI := Module.compHom X ι.toRingHom
  letI := Module.compHom X (ambient ι)
  exact IsScalarTower.of_compHom (Poly V) (Affine.RingOf Q) X

theorem complex_tower :
    letI := Module.compHom X (algebraMap ℂ R)
    letI := Module.compHom X (ambient ι)
    IsScalarTower ℂ (Poly V) X := by
  letI := Module.compHom X (algebraMap ℂ R)
  letI := Module.compHom X (ambient ι)
  constructor
  intro c a x
  change (ι.comp (Affine.restrict Q)) (c • a) • x =
    algebraMap ℂ R c • ((ι.comp (Affine.restrict Q)) a • x)
  rw [map_smul, Algebra.smul_def,mul_smul]

end BMSZ.AC.Rees
