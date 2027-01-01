import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceEval
import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.Orbit.Eigenflag.ImageCompletion
import CombUnipotent.Orbit.Eigenflag.OrbitAxes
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
    {d : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V}
    {j : End ℂ V →ₗ[ℂ] (C.g × ℂ)}
    {u : α → TrivSqZeroExt ℂ ℂ}
    {Z : Set (C.g × ℂ)}
    {xs : DualPart} {k : ℕ} {P : Submodule ℂ V}
set_option maxHeartbeats 2800000

/-- Evaluation at the fitted point reads the constant term of the translated polynomial. -/
theorem slice_center_value (ht : T ∈ C.p) (f : MvPolynomial ι ℂ) :
    MvPolynomial.aeval (0 : ι → ℂ) ((centeredChartShift b (⟨T, ht.1⟩, 0)) f) =
      MvPolynomial.aeval (b (⟨T, ht.1⟩, (0 : ℂ))) f := by
  simpa only [map_zero, zero_add] using
    slice_eval b (⟨T, ht.1⟩, (0 : ℂ)) (0 : C.g × ℂ) f

end BMSZ.Theory.LeviExtension.Effective
