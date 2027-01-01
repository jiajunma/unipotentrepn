import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceRegularPolynomial
import CombUnipotent.LeviExtension.SliceCenter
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

/-- A separating function stays nonzero near the chosen center. -/
theorem slice_stay (ht : T ∈ C.p) (s : MvPolynomial ι ℂ)
    (hs : MvPolynomial.aeval (b (⟨T, ht.1⟩, (0 : ℂ))) s ≠ 0) :
    near_zero w (fun x ↦ MvPolynomial.aeval (b (signedPath T d j x + (⟨T, ht.1⟩, (0 : ℂ)))) s ≠ 0) := by
  apply (slice_regular_polynomial (w := w) (d := d) (j := j) (b := b) ht s).nonzero
  simpa only [slice_center d j, zero_add] using hs

end BMSZ.Theory.LeviExtension.Effective
