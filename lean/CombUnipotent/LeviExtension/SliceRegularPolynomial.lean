import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceRegularShift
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

/-- Every polynomial is regular after restriction to the signed family. -/
theorem slice_regular_polynomial (ht : T ∈ C.p) (f : MvPolynomial ι ℂ) :
    BMSZ.Orbit.Eigenflag.regular w
      (fun x ↦ MvPolynomial.aeval (b (signedPath T d j x + (⟨T, ht.1⟩, (0 : ℂ)))) f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.aeval_C]
      exact BMSZ.Orbit.Eigenflag.regular.constant w _
  | add p q ihp ihq =>
      simpa only [map_add] using (ihp.add ihq)
  | mul_X p i ihp =>
      simp only [map_mul, MvPolynomial.aeval_X]
      exact ihp.mul (slice_regular_shift (b := b) (w := w) (d := d) (j := j) ht i)

end BMSZ.Theory.LeviExtension.Effective
