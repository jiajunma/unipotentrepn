import CombUnipotent.Orbit.Eigenflag.FixedSeries
import CombUnipotent.LeviExtension.SliceUnique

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

/-- The quotient projection intertwines the two power series charts. -/
theorem slice_factor
    (h : H ≤ K)
    (g : MvPowerSeries α ℂ ≃ₐ[ℂ] (P ⧸ H))
    (v : MvPowerSeries α ℂ ≃ₐ[ℂ] (P ⧸ K))
    (z : α → P)
    (hg : ∀ i, g (MvPowerSeries.X i) = Ideal.Quotient.mk H (z i))
    (hv : ∀ i, v (MvPowerSeries.X i) = Ideal.Quotient.mk K (z i)) :
    ∀ x, v x = (Ideal.Quotient.factorₐ ℂ h) (g x) := by
  refine slice_unique v ((Ideal.Quotient.factorₐ ℂ h).comp g.toAlgHom) ?_
  intro i
  change v (MvPowerSeries.X i) =
    Ideal.Quotient.factorₐ ℂ h (g (MvPowerSeries.X i))
  rw [hv i, hg i]
  rfl

end BMSZ.Theory.LeviExtension.Effective
