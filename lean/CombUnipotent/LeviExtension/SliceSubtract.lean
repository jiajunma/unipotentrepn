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

/-- Translation to the center recovers the signed locus. -/
theorem slice_subtract (hp : y.1.val ∈ C.p) (hc : Below y.1.val ys) (ht : y.2 = 0) :
    y + -(z, (0 : ℂ)) ∈ signedLocus C z.val ys := by
  change z.val + (y.1.val + -z.val) ∈ C.p ∧
    Below (z.val + (y.1.val + -z.val)) ys ∧ y.2 + -0 = 0
  have hmat : z.val + (y.1.val + -z.val) = y.1.val := by
    rw [add_comm y.1.val (-z.val), ← add_assoc, add_neg_cancel, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [hmat]
    exact hp
  · rw [hmat]
    exact hc
  · rw [ht, neg_zero, add_zero]

end BMSZ.Theory.LeviExtension.Effective
