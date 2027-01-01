import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceImage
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

/-- A locally vanishing component equation restricts the signed orbit chart. -/
theorem slice_near
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (hd : ∀ x, d x ∈ C.k ∧ ⁅d x, T⁆ = x.val)
    (f : MvPolynomial ι ℂ)
    (hF : near_zero w (fun x ↦ MvPolynomial.aeval (b (signedPath T d j x + (⟨T, ht.1⟩, (0 : ℂ)))) f = 0)) :
    near_zero w (fun x ↦ signedPath T d j x ∈ (signedLocus C T ys ∩ { y | MvPolynomial.aeval (b (y + (⟨T, ht.1⟩, (0 : ℂ)))) f = 0 })) := by
  exact near_zero.and (slice_image (w := w) ht hc hj (fun x ↦ (hd x).1)) hF

end BMSZ.Theory.LeviExtension.Effective
