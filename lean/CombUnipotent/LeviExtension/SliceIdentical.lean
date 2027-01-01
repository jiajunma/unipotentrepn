import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceExpansion
import CombUnipotent.LeviExtension.SliceSubseries
import CombUnipotent.LeviExtension.SliceExpanded
import CombUnipotent.LeviExtension.SliceEqual
import CombUnipotent.LeviExtension.SlicePath
import CombUnipotent.Orbit.Eigenflag.PolynomialCompletion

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

/-- All equations on the chosen subset already vanish in the signed completion. -/
theorem slice_identical
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (hd : ∀ x, d x ∈ C.k ∧ ⁅d x, T⁆ = x.val)
    (hs : Z ⊆ signedLocus C T ys)
    (hn : near_zero w (fun x ↦ signedPath T d j x ∈ Z)) :
    Ideal.span ((expand_at_zero ι ℂ) '' (vanishing_set b Z)) = Ideal.span ((expand_at_zero ι ℂ) '' (vanishing_set b (signedLocus C T ys))) := by
  obtain ⟨g, hg⟩ := slice_expansion (b := b) ht hc hp hw
  obtain ⟨v, hv⟩ := slice_subseries (b := b) ht hc hp hw hj hd hs hn
  exact slice_equal (slice_expanded (b := b) hs) g v
    (fun i ↦ (expand_at_zero ι ℂ) (W i)) hg hv

end BMSZ.Theory.LeviExtension.Effective
