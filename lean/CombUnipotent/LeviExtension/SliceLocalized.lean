import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceInvert
import CombUnipotent.LeviExtension.SliceCenterValue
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

/-- A denominator nonzero at the fitted point acts invertibly on the image completion. -/
theorem slice_localized
    (ht : T ∈ C.p)
    (xs : DualPart) (k : ℕ)
    (f : MvPolynomial ι ℂ)
    (hf : MvPolynomial.aeval (b (⟨T, ht.1⟩, (0 : ℂ))) f ≠ 0) :
    IsUnit (((image_class T xs k b).comp (centeredChartShift b (⟨T, ht.1⟩, 0))) f) := by
  change IsUnit (image_class T xs k b ((centeredChartShift b (⟨T, ht.1⟩, 0)) f))
  apply slice_invert (T := T) (xs := xs) (k := k) (b := b)
  rw [slice_center_value (b := b) ht f]
  exact hf

end BMSZ.Theory.LeviExtension.Effective
