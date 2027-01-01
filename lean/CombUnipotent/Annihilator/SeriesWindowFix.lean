import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]

/-- An operator fixing a mapped basis fixes its image. -/
theorem window_fix (N : Fibre R) {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (e : U →ₗ[ℂ] N.V) (a : R)
    (h : ∀ k, N.d a (e (finBasis ℂ U k)) = e (finBasis ℂ U k)) :
    ∀ x, N.d a (e x) = e x := by
  have he : (N.d a).comp e = e := by
    apply (finBasis ℂ U).ext
    intro k
    exact h k
  intro x
  simpa using LinearMap.congr_fun he x

end BMSZ.Counting.Continuation.AV.Packet
