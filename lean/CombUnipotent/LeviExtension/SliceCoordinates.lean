import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceCut
import CombUnipotent.LeviExtension.SliceExpansion
import CombUnipotent.LeviExtension.SliceTransfer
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

/-- The given section is bijective modulo the reduced signed ideal. -/
theorem slice_coordinates
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (hP : admissible C T xs k P)
    (u : MvPowerSeries α ℂ →ₐ[ℂ] (image_completion T xs k b))
    (hu : ∀ i, u (MvPowerSeries.X i) = (image_class T xs k b) (W i)) :
    Function.Bijective ((Ideal.Quotient.mkₐ ℂ ((Ideal.span (vanishing_set b (signedLocus C T ys))).map (image_class T xs k b).toRingHom)).comp u) := by
  obtain ⟨q, hq⟩ := slice_cut ht hc hp hw hP
  obtain ⟨g, hg⟩ := slice_expansion ht hc hp hw
  refine slice_transfer q g _ ?_
  intro i
  change g (MvPowerSeries.X i) =
    q (Ideal.Quotient.mk _ (u (MvPowerSeries.X i)))
  rw [hu i, hq (W i)]
  exact hg i

end BMSZ.Theory.LeviExtension.Effective
