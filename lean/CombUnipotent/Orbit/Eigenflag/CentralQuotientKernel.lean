import CombUnipotent.Orbit.Eigenflag.SignedSeries
import CombUnipotent.Orbit.Eigenflag.ScalarZero
import CombUnipotent.Orbit.Eigenflag.SeriesComplete
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The kernel on the central module -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module MvPowerSeries
open scoped Pointwise

/-- The kernel of the quotient map consists exactly of scalar multiples. -/
theorem central_quotient_kernel {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (z : A) (x : M) :
  (z • (⊤ : Submodule A M)).mkQ x = 0 ↔ ∃ y : M, x = z • y := by
  change (Submodule.Quotient.mk x : M ⧸ (z • (⊤ : Submodule A M))) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨y, _, hy⟩
    exact ⟨y, hy.symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, Submodule.mem_top, hy.symm⟩

end BMSZ.Orbit.Eigenflag
