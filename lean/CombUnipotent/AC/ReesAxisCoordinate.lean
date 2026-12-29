import CombUnipotent.AC.ReesAxisProjection
import CombUnipotent.AC.ReesSliceScalars
import CombUnipotent.AC.SliceRegular
import CombUnipotent.AC.TargetSymbols

/-! # Scaled Lie multiplication gives the actual polynomial action
-/

noncomputable section
namespace BMSZ.AC.Rees
open BMSZ Module BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open ClassicalSpace ClassicalSpace.PolarOrbit OrbitFibre.Regular

variable {A R M : Type} [Ring A] [Ring R] [Algebra ℂ A] [Algebra ℂ R]
    [AddCommGroup M] [Module A M]
    (σ : A →ₐ[ℂ] R) (hs : Function.Surjective σ) (p q : End A M) (h : Commute p q)
    (hz : killed σ.toRingHom (finalFibre p q h))
    {V : Type} [AddCommGroup V] [Module ℂ V] {Q : ClassicalSpace V}
    [FiniteDimensional ℂ V] (D : Q.g →ₗ[ℂ] A)
    (ι : Affine.RingOf Q →ₐ[ℂ] R)
    (hi : ∀ l, ι (Affine.coordinate Q l) = σ (D (HC.direction Q l)))

include hi in
theorem axis_coordinate (a : Coordinate V) (x : M) :
    let W := atZero σ.toRingHom hs (finalFibre p q h) hz
    letI := Module.compHom W (ambient ι)
    axisProjection σ hs p q h hz (D (HC.direction Q a) • x : M) =
      Module.toAddMonoidEnd (Poly V) W (MvPolynomial.X a) (axisProjection σ hs p q h hz x) := by
  let W := atZero σ.toRingHom hs (finalFibre p q h) hz
  letI := Module.compHom W (ambient ι)
  change axisProjection σ hs p q h hz (D (HC.direction Q a) • x : M) =
    Module.toAddMonoidEnd R W (ι (Affine.coordinate Q a)) (axisProjection σ hs p q h hz x)
  rw [hi,axis_projection_smul]

end BMSZ.AC.Rees
