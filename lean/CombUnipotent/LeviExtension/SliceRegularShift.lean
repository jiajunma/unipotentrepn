import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceRegular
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

/-- Unshifted coordinates remain regular along the Cayley family. -/
theorem slice_regular_shift (ht : T ∈ C.p) (i : ι) :
    BMSZ.Orbit.Eigenflag.regular w
      (fun x ↦ b (signedPath T d j x + (⟨T, ht.1⟩, (0 : ℂ))) i) := by
  simpa only [map_add, Pi.add_apply] using
    (slice_regular b w d j i).add
      (BMSZ.Orbit.Eigenflag.regular.constant w
        (b (⟨T, ht.1⟩, (0 : ℂ)) i))

end BMSZ.Theory.LeviExtension.Effective
