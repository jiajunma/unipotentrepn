import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceIdeal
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

/-- Compare the two presentations of the layer ideal inside the completed image. -/
theorem slice_translated (ht : T ∈ C.p) :
    (layerSupportIdeal b ys).map ((image_class T xs k b).comp (centeredChartShift b (⟨T, ht.1⟩, 0))).toRingHom =
      (Ideal.span (vanishing_set b (signedLocus C T ys))).map (image_class T xs k b).toRingHom := by
  change (layerSupportIdeal b ys).map
      ((image_class T xs k b).toRingHom.comp
        (centeredChartShift b (⟨T, ht.1⟩, 0)).toRingHom) = _
  rw [← Ideal.map_map]
  exact congrArg (fun I : Ideal (MvPolynomial ι ℂ) ↦
    I.map (image_class T xs k b).toRingHom)
    (slice_ideal b (⟨T, ht.1⟩ : C.g) ys)

end BMSZ.Theory.LeviExtension.Effective
