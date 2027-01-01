import CombUnipotent.LeviExtension.SliceLocus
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
    {ι α : Type} [Finite ι] [Finite α]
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

/-- The orbit inclusion keeps the selected positive variables. -/
theorem slice_variables
    (g : MvPowerSeries (Option α) ℂ →ₐ[ℂ] (image_completion T xs k b))
    (hg : ∀ i, g (MvPowerSeries.X (some i)) = (image_class T xs k b) (W i)) :
    ∀ i, (g.comp (orbit_section α)) (MvPowerSeries.X i) = (image_class T xs k b) (W i) := by
  intro i
  have hX : orbit_section α (MvPowerSeries.X i) = MvPowerSeries.X (some i) :=
    centered_subst_X _ _
  rw [AlgHom.comp_apply, hX]
  exact hg i

end BMSZ.Theory.LeviExtension.Effective
