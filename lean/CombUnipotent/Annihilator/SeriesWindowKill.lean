import CombUnipotent.Annihilator.SeriesWindowTrace

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Packet
open Wall Module
open scoped Classical
variable {R ι : Type} [Ring R] [Algebra ℂ R] [Fintype ι]

/-- An operator killing a mapped basis kills its image. -/
theorem window_kill (N : Fibre R) {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (e : U →ₗ[ℂ] N.V) (a : R)
    (h : ∀ k, N.d a (e (finBasis ℂ U k)) = 0) :
    ∀ x, N.d a (e x) = 0 := by
  have hcomp : (N.d a).comp e = 0 := by
    apply (Module.finBasis ℂ U).ext
    intro k
    simpa using h k
  intro x
  simpa using LinearMap.congr_fun hcomp x

end BMSZ.Counting.Continuation.AV.Packet
