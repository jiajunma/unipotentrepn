import CombUnipotent.AC.ReesSliceScalars
import CombUnipotent.AC.ReesLeading
import CombUnipotent.AC.ReesGradedSeparation

/-! # Positive degree of each linear coordinate on the special fibre
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre.Polarized
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V G R : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [Ring R] [Algebra ℂ R] {Q : ClassicalSpace V}
    (s : Cover G Q) (ι : Affine.RingOf Q →ₐ[ℂ] R) (u : G →* Rˣ) (X : ModuleCat.{0} R)

/-- Only separation and degree one on the linear symbols are needed.
A shift of the bottom degree has no effect. -/
def positiveDegrees : Prop :=
  letI := Module.compHom X (algebraMap ℂ R)
  letI := Module.compHom X (ambient ι)
  ∃ E : ℕ → End ℂ X, (∀ x : X, (∀ n, E n x = 0) → x = 0) ∧
    (∀ a : Coordinate V, ∀ x : X, E 0 ((MvPolynomial.X a : Poly V) • x) = 0) ∧
    (∀ n : ℕ, ∀ a : Coordinate V, ∀ x : X,
      E (n+1) ((MvPolynomial.X a : Poly V) • x) = (MvPolynomial.X a : Poly V) • E n x)

theorem separated_of_positive (h : positiveDegrees ι X) :
    letI := Module.compHom X (ambient ι)
    ∀ x : X, (∀ n, x ∈ power X (point (0 : End ℂ V)).asIdeal n) → x = 0 := by
  letI := Module.compHom X (algebraMap ℂ R)
  letI := Module.compHom X (ambient ι)
  letI : IsScalarTower ℂ (Poly V) X := complex_tower ι X
  obtain ⟨E,he,hz,hs⟩ := h
  exact graded_separation E he (leading_term E hz hs)

end BMSZ.AC.Rees
