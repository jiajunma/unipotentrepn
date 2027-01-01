import CombUnipotent.Orbit.Eigenflag.FixedSeries
import CombUnipotent.LeviExtension.SliceBijective

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag
open scoped Classical
variable {A B P R : Type} [CommRing A] [CommRing B] [CommRing P] [CommRing R]
    [Algebra ℂ B] [Algebra ℂ P] [Algebra ℂ R]
    {φ : A →+* B} {ψ : A →+* P} {H K : Ideal P} {J : Ideal B}
    {e : B ≃ₐ[ℂ] (P ⧸ H)}
    {α : Type} [Finite α]

set_option maxHeartbeats 1200000

/-- Recover the series isomorphism from matching values in a second model. -/
theorem slice_transfer
    (q : B ≃ₐ[ℂ] R)
    (g : MvPowerSeries α ℂ ≃ₐ[ℂ] R)
    (u : MvPowerSeries α ℂ →ₐ[ℂ] B)
    (h : ∀ i, g (MvPowerSeries.X i) = q (u (MvPowerSeries.X i))) :
    Function.Bijective u := by
  apply slice_bijective (g.trans q.symm) u
  intro i
  rw [AlgEquiv.trans_apply, h i, AlgEquiv.symm_apply_apply]

end BMSZ.Theory.LeviExtension.Effective
