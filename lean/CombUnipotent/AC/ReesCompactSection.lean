import CombUnipotent.AC.ReesConjugateRegular
import CombUnipotent.AC.ReesConjugateAverage
import CombUnipotent.AC.ReesAverageSection
import CombUnipotent.AC.ReesAverageIntertwines

/-! # Equivariant sections by averaging on the classical compact cover
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Analysis.SectionTen.Moment OrbitFibre
open ClassicalSpace ClassicalSpace.PolarOrbit
open scoped Classical

variable {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G]
    [FiniteDimensional ℂ V] {Q : ClassicalSpace V} {s : Cover G Q}
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {v : G →* End ℂ X} {u : G →* End ℂ Y}
    (hr : Rational s v) (ht : Rational s u)

include hr ht in
theorem compact_section (hs : ClassicalCover s) (q : X →ₗ[ℂ] Y)
    (hq : Function.Surjective q) (he : ∀ g x, q (v g x) = u g (q x)) :
    ∃ A : Y →ₗ[ℂ] X, (∀ y, q (A y) = y) ∧ ∀ g y, A (u g y) = v g (A y) := by
  obtain ⟨j,hj⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  obtain ⟨R,hR,hi⟩ := whole_mean hs
  obtain ⟨A,ha⟩ := conjugate_average hr ht j R
  exact ⟨A,averaged_section v u j A R ha hR q he (fun y ↦ DFunLike.congr_fun hj y),
    averaged_equivariant v u j A R ha
      (fun y l ↦ hi _ (conjugate_regular hr ht j hs y l))⟩

end BMSZ.AC.Rees
