import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceSection
import CombUnipotent.LeviExtension.SliceIdentical
import CombUnipotent.LeviExtension.SliceMeet
import CombUnipotent.LeviExtension.SliceEquation
import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.Orbit.Eigenflag.MovingIncidence
import CombUnipotent.Orbit.Eigenflag.ImageEquations
import CombUnipotent.Orbit.Eigenflag.ImageCompletion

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
set_option maxHeartbeats 1400000

/-- A central plane forces the image equations to vanish in the signed completion. -/
theorem slice_containment
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (hP : admissible C T xs k P) :
    (image_equations T xs k b).map (expand_at_zero ι ℂ).toRingHom ≤ Ideal.span ((expand_at_zero ι ℂ) '' (vanishing_set b (signedLocus C T ys))) := by
  obtain ⟨j, hj⟩ := slice_section C
  obtain ⟨d, hd⟩ := orbit_chart_lift C T ht
  have heq :
      Ideal.span ((expand_at_zero ι ℂ) '' (vanishing_set b
        (signedLocus C T ys ∩ incidence_image C T xs k))) =
        Ideal.span ((expand_at_zero ι ℂ) ''
          (vanishing_set b (signedLocus C T ys))) :=
    slice_identical (C := C) (T := T) (ys := ys) (b := b) (w := w) (p := p)
      (W := W) (j := j) (d := d) ht hc hp hw hj hd Set.inter_subset_left
      (slice_meet ht hc hP hj hd)
  rw [← heq]
  exact slice_equation (C := C) (T := T) (xs := xs) (k := k) (b := b)
    (Z := signedLocus C T ys ∩ incidence_image C T xs k) Set.inter_subset_right

end BMSZ.Theory.LeviExtension.Effective
