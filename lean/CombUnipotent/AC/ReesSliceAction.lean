import CombUnipotent.AC.ReesSliceScalars
import CombUnipotent.Analysis.IntegralPolarAction

/-! # Semilinearity from conjugation of coordinate operators
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Regular OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    {R : Type} [Ring R] [Algebra ℂ R] (ι : Affine.RingOf Q →ₐ[ℂ] R)
    (X : ModuleCat.{0} R)
variable {G : Type} [Group G] (s : Cover G Q) (u : G →* Rˣ)
    (hc : ∀ g a, ι (Affine.action s g a) = (u g : R) * ι a * (↑(u g)⁻¹ : R))

include hc in
theorem slice_action :
    letI := Module.compHom X (algebraMap ℂ R)
    letI := Module.compHom X (ambient ι)
    letI : IsScalarTower ℂ (Poly V) X := complex_tower ι X
    Compatible s (move u X) := by
  letI := Module.compHom X (algebraMap ℂ R)
  letI := Module.compHom X (ambient ι)
  letI : IsScalarTower ℂ (Poly V) X := complex_tower ι X
  refine ⟨?_,?_,?_,?_⟩
  · intro x
    change (u 1 : R) • x = x
    rw [map_one,Units.val_one,one_smul]
  · intro g k x
    change (u (g*k) : R) • x = (u g : R) • ((u k : R) • x)
    rw [map_mul,Units.val_mul,mul_smul]
  · intro g c x
    exact map_smul (linearMove u ℂ X g) c x
  · intro g p x
    change (u g : R) • (ι (Affine.restrict Q p) • x) =
      ι (Affine.action s g (Affine.restrict Q p)) • ((u g : R) • x)
    rw [hc,← mul_smul,← mul_smul,mul_assoc,Units.inv_mul,mul_one]

end BMSZ.AC.Rees
