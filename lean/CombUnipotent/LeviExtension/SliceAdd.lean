import CombUnipotent.LeviExtension.SliceLocus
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

/-- The translated locus has the original power profile and parameter. -/
theorem slice_add (hy : y ∈ signedLocus C z.val ys) :
    (y + (z, (0 : ℂ))).1.val ∈ C.p ∧
      Below (y + (z, (0 : ℂ))).1.val ys ∧ (y + (z, (0 : ℂ))).2 = 0 := by
  change y.1.val + z.val ∈ C.p ∧ Below (y.1.val + z.val) ys ∧ y.2 + (0 : ℂ) = 0
  rw [add_comm y.1.val z.val]
  exact ⟨hy.1, hy.2.1, by simpa using hy.2.2⟩

end BMSZ.Theory.LeviExtension.Effective
