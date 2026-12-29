import CombUnipotent.AC.ReesSliceDomain

/-! # Transfer finiteness from the slice to the polynomial ring
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    {R : Type} [Ring R] [Algebra ℂ R] (ι : Affine.RingOf Q →ₐ[ℂ] R)
    (X : ModuleCat.{0} R)

theorem axis_finite (hf : Orbit.finiteOver ι X) :
    letI := Module.compHom X (ambient ι)
    Module.Finite (Poly V) X := by
  let := Module.compHom X ι.toRingHom
  let := Module.compHom X (ambient ι)
  let : IsScalarTower (Poly V) (Affine.RingOf Q) X := slice_tower ι X
  exact (Affine.finite_iff (Q := Q)).mpr hf

end BMSZ.AC.Rees
