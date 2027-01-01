import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceCompact
import CombUnipotent.LeviExtension.SlicePlane
import CombUnipotent.LeviExtension.SliceIncidence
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

/-- The signed Cayley family lies in the projected incidence near zero. -/
theorem slice_open
    (ht : T ∈ C.p)
    (hP : admissible C T xs k P)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (hd : ∀ x, d x ∈ C.k ∧ ⁅d x, T⁆ = x.val) :
    near_zero w (fun x ↦ signedPath T d j x ∈ incidence_image C T xs k) := by
  refine ((slice_compact (w := w) ht (fun x ↦ (hd x).1)).and
    (orbit_chart_regular w d C (fun x ↦ (hd x).1))).mono ?_
  intro x hx
  exact slice_incidence ht hj (conjugated (motion d x) T) hx.1
    (slice_plane ht hP (motion d x) hx.2.1 hx.2.2)

end BMSZ.Theory.LeviExtension.Effective
