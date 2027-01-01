import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceEval
import CombUnipotent.LeviExtension.SliceAdd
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

/-- The shifted support ideal vanishes on the translated reduced locus. -/
theorem slice_vanish (z : C.g) (hf : f ∈ layerSupportIdeal b ys) :
    (centeredChartShift b (z, (0 : ℂ))) f ∈
      vanishing_set b (signedLocus C z.val ys) := by
  intro y hy
  rw [slice_eval b (z, (0 : ℂ)) y f]
  obtain ⟨h1, h2, h3⟩ := slice_add (y := y) hy
  exact (layer_support_kernel (ys := ys) b f).mp hf
    (y + (z, (0 : ℂ))) h1 h2 h3

end BMSZ.Theory.LeviExtension.Effective
