import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceCut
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

/-- An expanded vanishing equation lies in the extended support ideal. -/
theorem slice_kernel
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (hP : admissible C T xs k P)
    (f : MvPolynomial ι ℂ)
    (h : expand_at_zero ι ℂ f ∈ Ideal.span ((expand_at_zero ι ℂ) '' (vanishing_set b (signedLocus C T ys)))) :
    (image_class T xs k b) f ∈ (Ideal.span (vanishing_set b (signedLocus C T ys))).map (image_class T xs k b).toRingHom := by
  obtain ⟨q, hq⟩ := slice_cut ht hc hp hw hP
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  apply q.injective
  rw [map_zero, hq f]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr h

end BMSZ.Theory.LeviExtension.Effective
