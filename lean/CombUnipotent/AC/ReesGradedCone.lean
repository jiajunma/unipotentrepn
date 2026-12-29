import CombUnipotent.AC.ReesAdmissibleSupport
import CombUnipotent.AC.ReesGroupOperators
import CombUnipotent.AC.ReesSliceDegree
import CombUnipotent.AC.ReesSliceDomain
import CombUnipotent.AC.ReesNilpotentCover

/-! # The nilpotent cone bound for a finite graded compact module
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical
open BMSZ.Orbit.Levi BMSZ.AC.Orbit Cycle Cayley.KS
open scoped Fibres
open Analysis.SectionTen.HarishChandra

variable {V G R : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [Ring R] [Algebra ℂ R] {Q : ClassicalSpace V}
    (s : Cover G Q) (ι : Affine.RingOf Q →ₐ[ℂ] R) (u : G →* Rˣ) (X : ModuleCat.{0} R)
variable [FiniteDimensional ℂ V]
    (hc : ∀ g a, ι (Affine.action s g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))

include hc in
theorem graded_cone (hf : finiteOver ι X) (hr : rationalDomain s u X)
    (ht : FiniteTypes (operators u X)) (he : positiveDegrees ι X) :
    onSet ι (nilpotentPoints Q (finrank ℂ V)) X := by
  letI := Module.compHom X (algebraMap ℂ R)
  letI := Module.compHom X ι.toRingHom
  letI := Module.compHom X (ambient ι)
  letI : IsScalarTower ℂ (Poly V) X := complex_tower ι X
  letI : IsScalarTower (Poly V) (Affine.RingOf Q) X := slice_tower ι X
  have : Module.Finite (Poly V) X := (Affine.finite_iff (Q := Q)).mpr hf
  have ha := Affine.on_slice Q X
  have := ha.noetherian
  refine (onSet_iff ι).mpr ⟨hf,?_⟩
  intro e h
  obtain ⟨x,rfl⟩ := (Affine.points Q).surjective e
  refine ⟨x,?_,rfl⟩
  exact nilpotent_support (slice_action ι X s u hc) ha hr ht
    (separated_of_positive ι X he) ((eval_mem_points ι X hf x).mp h)

end BMSZ.AC.Rees
