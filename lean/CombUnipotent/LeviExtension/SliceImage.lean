import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceCompact
import CombUnipotent.LeviExtension.SliceUnits
import CombUnipotent.LeviExtension.SlicePoint
import CombUnipotent.LeviExtension.SliceColumns
import CombUnipotent.LeviExtension.SlicePath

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

/-- The Cayley orbit family lands in the reduced signed locus on a principal open. -/
theorem slice_image
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (hk : ∀ x, d x ∈ C.k) :
    near_zero w (fun x ↦ signedPath T d j x ∈ signedLocus C T ys) := by
  refine (near_zero.and (slice_compact (w := w) ht hk)
    (slice_units (w := w) hk)).mono ?_
  intro x hx
  change j (conjugated (motion d x) T - T) ∈ signedLocus C T ys
  exact slice_point ht hj (conjugated (motion d x) T) hx.1
    (slice_columns hc (motion d x) hx.2)

end BMSZ.Theory.LeviExtension.Effective
