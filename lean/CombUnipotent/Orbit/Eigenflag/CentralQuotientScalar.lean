import CombUnipotent.Orbit.Eigenflag.SignedSeries
import CombUnipotent.Orbit.Eigenflag.ScalarZero
import CombUnipotent.Orbit.Eigenflag.SeriesComplete
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Reduction of the coefficient action -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module MvPowerSeries
open scoped Pointwise

/-- Congruent coefficients act identically after reduction. -/
theorem central_quotient_scalar {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (z : A) (x : M) (a b : A) (h : z ∣ a - b) :
  (z • (⊤ : Submodule A M)).mkQ (a • x) =
        (z • (⊤ : Submodule A M)).mkQ (b • x) := by
  apply sub_eq_zero.mp
  rw [← _root_.map_sub, ← sub_smul]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  obtain ⟨c, hc⟩ := h
  rw [hc, mul_smul]
  apply (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
  exact ⟨c • x, by simp, rfl⟩

end BMSZ.Orbit.Eigenflag
