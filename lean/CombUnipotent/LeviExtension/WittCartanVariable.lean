import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # Evaluating the single polynomial variable gives its defining linear form -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC LaurentPolynomial
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)

/-- Evaluating the single polynomial variable gives its defining linear form. -/
theorem witt_cartan_variable (l : Coordinate V) (g : G) (y : End ℂ (middle Q E)) :
    let p : Poly (middle Q E) :=
      MvPolynomial.X ((l.comp (s.rep g).conj.toLinearMap).comp (middleLift hE))
    ev y p = l ((s.rep g).conj (middleLift hE y)) := by
  dsimp only
  unfold ev
  rw [MvPolynomial.eval_X]
  rfl

end BMSZ.Theory.LeviExtension.Effective
