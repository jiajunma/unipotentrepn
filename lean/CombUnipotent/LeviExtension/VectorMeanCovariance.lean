import CombUnipotent.LeviExtension.RegularFiniteValues
import CombUnipotent.LeviExtension.RegularCoordinate
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Covariance of a coordinatewise mean -/

namespace BMSZ.Theory.LeviExtension.CompactBase
open Module Effective

/-- Invariance is needed only on the regular scalar coordinates of
the integrand. No continuity of an arbitrary algebraic dual is used. -/
theorem vector_mean_covariance {H U : Type} [Group H] [AddCommGroup U] [Module ℂ U]
    {A : Subalgebra ℂ (H → ℂ)} (R : Dual ℂ (H → ℂ)) (M : (H → U) →ₗ[ℂ] U)
    (hM : ∀ y : H → U, FiniteDimensional ℂ (Submodule.span ℂ (Set.range y)) →
      ∀ l : Dual ℂ U, l (M y) = R (fun h ↦ l (y h)))
    {x y : H → U} (hx : x ∈ regular A U) (hy : y ∈ regular A U)
    (k : H) (hk : ∀ c ∈ A, R (fun h ↦ c (k*h)) = R c)
    (D : End ℂ U) (he : ∀ h, x h = D (y (k*h))) :
    M x = D (M y) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub, sub_eq_zero, hM _ (regular_finite_values hx)]
  change R _ = (l.comp D) (M y)
  rw [hM _ (regular_finite_values hy), ← hk _ (regular_coordinate hy (l.comp D))]
  exact congrArg R (funext fun h ↦ congrArg l (he h))

end BMSZ.Theory.LeviExtension.CompactBase
