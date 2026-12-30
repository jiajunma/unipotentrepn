import CombUnipotent.Orbit.Eigenflag.SignedSeries
import CombUnipotent.Orbit.Eigenflag.ScalarZero
import CombUnipotent.Orbit.Eigenflag.SeriesComplete
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Module.Submodule.Pointwise
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Lifting vectors in the central module -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module MvPowerSeries
open scoped Pointwise

/-- Each basis of the actual reduction admits a simultaneous choice of lifts. -/
theorem central_lift_basis {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (z : A)
    {S : Type} [CommRing S] [Algebra S A] [Module S M] [IsScalarTower S A M]
    {ι : Type} (b : Basis ι S (M ⧸ (z • (⊤ : Submodule A M)))) :
  ∃ v : ι → M, ∀ i, (z • (⊤ : Submodule A M)).mkQ (v i) = b i := by
  choose v hv using fun i ↦ (z • (⊤ : Submodule A M)).mkQ_surjective (b i)
  exact ⟨v, hv⟩

end BMSZ.Orbit.Eigenflag
