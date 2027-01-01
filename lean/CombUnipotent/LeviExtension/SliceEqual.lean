import CombUnipotent.Orbit.Eigenflag.FixedSeries
import CombUnipotent.LeviExtension.SliceFactor
import CombUnipotent.LeviExtension.SliceFaithful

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

/-- Equal orbit coordinates force equality of the expanded ideals. -/
theorem slice_equal
    (h : H ≤ K)
    (g : MvPowerSeries α ℂ ≃ₐ[ℂ] (P ⧸ H))
    (v : MvPowerSeries α ℂ ≃ₐ[ℂ] (P ⧸ K))
    (z : α → P)
    (hg : ∀ i, g (MvPowerSeries.X i) = Ideal.Quotient.mk H (z i))
    (hv : ∀ i, v (MvPowerSeries.X i) = Ideal.Quotient.mk K (z i)) :
    K = H := by
  apply slice_faithful h
  intro a b hab
  obtain ⟨x, hx⟩ := g.surjective a
  obtain ⟨y, hy⟩ := g.surjective b
  have hxy : x = y := by
    apply v.injective
    calc
      v x = (Ideal.Quotient.factorₐ ℂ h) (g x) :=
        slice_factor h g v z hg hv x
      _ = (Ideal.Quotient.factorₐ ℂ h) a := by rw [hx]
      _ = (Ideal.Quotient.factorₐ ℂ h) b := hab
      _ = (Ideal.Quotient.factorₐ ℂ h) (g y) := by rw [hy]
      _ = v y := (slice_factor h g v z hg hv y).symm
  calc
    a = g x := hx.symm
    _ = g y := congrArg g hxy
    _ = b := hy

end BMSZ.Theory.LeviExtension.Effective
