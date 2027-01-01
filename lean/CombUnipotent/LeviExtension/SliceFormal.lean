import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceIdentical
import CombUnipotent.LeviExtension.SliceNear
import CombUnipotent.LeviExtension.SliceOnPart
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

/-- A locally vanishing component equation vanishes in the signed completion. -/
theorem slice_formal
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (hd : ∀ x, d x ∈ C.k ∧ ⁅d x, T⁆ = x.val)
    (f : MvPolynomial ι ℂ)
    (hF : near_zero w (fun x ↦ MvPolynomial.aeval (b (signedPath T d j x + (⟨T, ht.1⟩, (0 : ℂ)))) f = 0)) :
    (expand_at_zero ι ℂ ((centeredChartShift b (⟨T, ht.1⟩, 0)) f)) ∈ Ideal.span ((expand_at_zero ι ℂ) '' (vanishing_set b (signedLocus C T ys))) := by
  have hgen : ∀ (Z : Set (C.g × ℂ)) (q : MvPolynomial ι ℂ),
      Z ⊆ signedLocus C T ys →
      near_zero w (fun x ↦ signedPath T d j x ∈ Z) →
      q ∈ vanishing_set b Z →
      expand_at_zero ι ℂ q ∈
        Ideal.span ((expand_at_zero ι ℂ) ''
          (vanishing_set b (signedLocus C T ys))) := by
    intro Z q hZ hn hq
    have h := slice_identical (C := C) (T := T) (ys := ys) (b := b)
      (w := w) (W := W) (p := p) (j := j) (d := d) (Z := Z)
      ht hc hp hw hj hd hZ hn
    exact h.le (Ideal.subset_span
      (Set.mem_image_of_mem (expand_at_zero ι ℂ) hq))
  exact hgen _ _ Set.inter_subset_left
    (slice_near (w := w) (b := b) (j := j) (d := d) ht hc hj hd f hF)
    (slice_on_part (ys := ys) (b := b) ht f)

end BMSZ.Theory.LeviExtension.Effective
