import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceSection
import CombUnipotent.LeviExtension.SliceCenter
import CombUnipotent.LeviExtension.SliceRegular
import CombUnipotent.LeviExtension.SliceImage
import CombUnipotent.LeviExtension.SliceSeparation
import CombUnipotent.LeviExtension.SliceDifferential
import CombUnipotent.LeviExtension.OrbitChartLift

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

/-- The signed orbit coordinates give the completed local ring of the reduced support. -/
theorem slice_chart
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W) :
    ∃ g : MvPowerSeries α ℂ ≃ₐ[ℂ] AdicCompletion (variable_ideal (vanishing_set b (signedLocus C T ys))) (MvPolynomial ι ℂ ⧸ Ideal.span (vanishing_set b (signedLocus C T ys))),
      ∀ i, g (MvPowerSeries.X i) = AdicCompletion.of _ _ (Ideal.Quotient.mk _ (W i)) := by
  obtain ⟨j, hj⟩ := slice_section C
  obtain ⟨d, hd⟩ := orbit_chart_lift C T ht
  exact regular_chart (F := signedPath T d j) (S := signedLocus C T ys) (D := id) hw
    (slice_center d j)
    (slice_regular b w d j)
    (slice_image (d := d) (j := j) ht hc hj (fun x ↦ (hd x).1))
    (fun _ _ ha hb he ↦ slice_separation ht hc hp hw ha hb he)
    (slice_differential (d := d) (j := j) hp hj hd)
    Function.injective_id

end BMSZ.Theory.LeviExtension.Effective
