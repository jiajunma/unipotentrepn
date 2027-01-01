import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceTranslate
import CombUnipotent.LeviExtension.SliceFamily
import CombUnipotent.LeviExtension.OrbitChartLinear
import CombUnipotent.Orbit.Eigenflag.RegularDeterminant

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : End ℂ V} {ys : DualPart}
    {ι α : Type} [Finite ι] [Finite α]
    {b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {a c : ι → TrivSqZeroExt ℂ ℂ}
    {p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p)}
    {w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ)}
    {W : α → MvPolynomial ι ℂ}
    {d : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V}
    {j : End ℂ V →ₗ[ℂ] (C.g × ℂ)}
    {u : α → TrivSqZeroExt ℂ ℂ}
    {D : ILS}
open BMSZ.ClassicalSpace.PolarOrbit
set_option maxHeartbeats 1800000

/-- The unshifted chart coordinate is the actual conjugated endomorphism at time zero. -/
theorem slice_position (ht : T ∈ C.p) (hj : ∀ z : C.g, j z.val = (z, 0)) (A : End ℂ V)
    (hA : A ∈ C.p) :
    j (A - T) + (⟨T, ht.1⟩, (0 : ℂ)) = (⟨A, hA.1⟩, (0 : ℂ)) := by
  apply Prod.ext
  · apply Subtype.ext
    change (j (A - T)).1.val + T = A
    rw [add_comm]
    exact (slice_translate ht hj A hA).1
  · change (j (A - T)).2 + 0 = 0
    rw [add_zero]
    exact (slice_translate ht hj A hA).2

end BMSZ.Theory.LeviExtension.Effective
