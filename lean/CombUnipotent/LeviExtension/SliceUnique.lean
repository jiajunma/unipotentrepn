import CombUnipotent.Orbit.Eigenflag.FixedSeries
import CombUnipotent.LeviExtension.SliceFix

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

/-- Agreement on coordinates forces the entire series map. -/
theorem slice_unique (q : MvPowerSeries α ℂ ≃ₐ[ℂ] B)
    (u : MvPowerSeries α ℂ →ₐ[ℂ] B)
    (hq : ∀ i, q (MvPowerSeries.X i) = u (MvPowerSeries.X i)) :
    ∀ x, q x = u x := by
  intro x
  apply q.symm.injective
  rw [q.symm_apply_apply]
  exact (fixed_series (slice_fix q u hq) x).symm

end BMSZ.Theory.LeviExtension.Effective
