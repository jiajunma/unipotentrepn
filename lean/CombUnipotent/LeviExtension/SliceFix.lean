import CombUnipotent.Orbit.Eigenflag.FixedSeries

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

/-- Transport a series map to an endomorphism fixing each variable. -/
theorem slice_fix (q : MvPowerSeries α ℂ ≃ₐ[ℂ] B)
    (u : MvPowerSeries α ℂ →ₐ[ℂ] B)
    (hq : ∀ i, q (MvPowerSeries.X i) = u (MvPowerSeries.X i)) :
    ∀ i, (q.symm.toAlgHom.comp u) (MvPowerSeries.X i) = MvPowerSeries.X i := by
  intro i
  change q.symm (u (MvPowerSeries.X i)) = MvPowerSeries.X i
  rw [← hq i]
  exact q.symm_apply_apply _

end BMSZ.Theory.LeviExtension.Effective
