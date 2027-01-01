import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceEval
import CombUnipotent.LeviExtension.SliceSubtract
import CombUnipotent.LeviExtension.CenteredChartEval
import CombUnipotent.LeviExtension.CenteredChartInverse
import CombUnipotent.LeviExtension.LayerSupportKernel

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : End ℂ V} {ys : DualPart}
    {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α]
    {b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {a c : ι → TrivSqZeroExt ℂ ℂ}
    {p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p)}
    {w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ)}
    {W : α → MvPolynomial ι ℂ}
    {z : C.g} {f : MvPolynomial ι ℂ} {y : C.g × ℂ}

/-- Pull the translated vanishing polynomials back to unshifted support. -/
theorem slice_restore (hf : f ∈ vanishing_set b (signedLocus C z.val ys)) :
    centeredChartShift b (-(z, (0 : ℂ))) f ∈ layerSupportIdeal b ys := by
  apply (layer_support_kernel (ys := ys) b _).mpr
  intro y hp hc ht
  rw [slice_eval b (-(z, (0 : ℂ))) y f]
  exact hf _ (slice_subtract (z := z) (y := y) hp hc ht)

end BMSZ.Theory.LeviExtension.Effective
