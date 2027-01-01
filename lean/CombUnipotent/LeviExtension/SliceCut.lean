import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceContainment
import CombUnipotent.LeviExtension.SliceRealization
import CombUnipotent.LeviExtension.SliceCompare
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

/-- Pass from the image completion to the signed support quotient. -/
theorem slice_cut
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (hP : admissible C T xs k P) :
    ∃ q : ((image_completion T xs k b) ⧸ (Ideal.span (vanishing_set b (signedLocus C T ys))).map (image_class T xs k b).toRingHom) ≃ₐ[ℂ] (MvPowerSeries ι ℂ ⧸ Ideal.span ((expand_at_zero ι ℂ) '' (vanishing_set b (signedLocus C T ys)))),
      ∀ a, q (Ideal.Quotient.mk _ ((image_class T xs k b) a)) = Ideal.Quotient.mk _ ((expand_at_zero ι ℂ) a) := by
  obtain ⟨e, he⟩ := slice_realization b T xs k
  have h :
      (image_equations T xs k b).map (expand_at_zero ι ℂ).toRingHom ≤
        (Ideal.span (vanishing_set b (signedLocus C T ys))).map
          (expand_at_zero ι ℂ).toRingHom := by
    rw [Ideal.map_span]
    exact slice_containment ht hc hp hw hP
  have hq := slice_compare (e := e)
    (φ := (image_class T xs k b).toRingHom)
    (ψ := (expand_at_zero ι ℂ).toRingHom) he
    (Ideal.span (vanishing_set b (signedLocus C T ys))) h
  rw [Ideal.map_span (expand_at_zero ι ℂ).toRingHom] at hq
  exact hq

end BMSZ.Theory.LeviExtension.Effective
