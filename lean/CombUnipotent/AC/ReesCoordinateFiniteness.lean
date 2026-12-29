import CombUnipotent.AC.OrbitPointAction
import CombUnipotent.AC.ReesFiniteFromOperators
import CombUnipotent.AC.ReesRationalDomain
import CombUnipotent.AC.LocalAction
import CombUnipotent.AC.SliceAlgebra

/-! # Finite slice module from the algebra of symbols and compact operators
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit BMSZ.AC.Orbit
open scoped Classical

variable {V G R : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [Ring R] [Algebra ℂ R] {Q : ClassicalSpace V}
    (s : Cover G Q) (ι : Affine.RingOf Q →ₐ[ℂ] R) (u : G →* Rˣ) (X : ModuleCat.{0} R)
variable [FiniteDimensional ℂ V]
    (hc : ∀ g a, ι (Affine.action s g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))

include hc in
theorem finite_on_slice [Module.Finite R X] (hr : rationalDomain s u X)
    (hg : Algebra.adjoin ℂ (Set.range ι ∪ Set.range fun g : G ↦ (u g : R)) = ⊤) :
    finiteOver ι X := by
  letI := Module.compHom X (algebraMap ℂ R)
  letI := Module.compHom X ι.toRingHom
  letI : IsScalarTower ℂ (Affine.RingOf Q) X := by
    constructor
    intro c a x
    change ι (c • a) • x = algebraMap ℂ R c • (ι a • x)
    rw [map_smul, Algebra.smul_def,mul_smul]
  refine finite_coordinates (M := X) ι u (fun _ _ ↦ rfl) hg ?_ ?_
  · intro g a
    exact ⟨Affine.action s g a,by rw [hc,mul_assoc,Units.inv_mul,mul_one]⟩
  exact fun x ↦ (Mixed.local_of_rational hr x).1

end BMSZ.AC.Rees
