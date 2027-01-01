import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceRealization
import CombUnipotent.LeviExtension.SliceConstant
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

/-- A nonvanishing polynomial remains invertible in the completed image. -/
theorem slice_invert (f : MvPolynomial ι ℂ)
    (hf : MvPolynomial.aeval (0 : ι → ℂ) f ≠ 0) :
    IsUnit (image_class T xs k b f) := by
  obtain ⟨e, he⟩ := slice_realization b T xs k
  let I := (image_equations T xs k b).map (expand_at_zero ι ℂ).toRingHom
  have h := (slice_constant f hf).map (Ideal.Quotient.mk I)
  have h' := h.map e.symm.toRingHom
  rw [← he f] at h'
  simpa using h'

end BMSZ.Theory.LeviExtension.Effective
