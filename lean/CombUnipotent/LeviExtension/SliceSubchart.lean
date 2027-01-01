import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceCenter
import CombUnipotent.LeviExtension.SliceRegular
import CombUnipotent.LeviExtension.SliceSeparation
import CombUnipotent.LeviExtension.SliceMonotone
import CombUnipotent.LeviExtension.SliceDifferential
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

/-- Any signed subset containing the local Cayley family has the same orbit chart. -/
theorem slice_subchart
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (hd : ∀ x, d x ∈ C.k ∧ ⁅d x, T⁆ = x.val)
    (hs : Z ⊆ signedLocus C T ys)
    (hn : near_zero w (fun x ↦ signedPath T d j x ∈ Z)) :
    ∃ g : MvPowerSeries α ℂ ≃ₐ[ℂ] AdicCompletion (variable_ideal (vanishing_set b Z)) (MvPolynomial ι ℂ ⧸ Ideal.span (vanishing_set b Z)),
      ∀ i, g (MvPowerSeries.X i) = AdicCompletion.of _ _ (Ideal.Quotient.mk _ (W i)) := by
  refine regular_chart (F := signedPath T d j) (S := Z) (D := id) hw
    (slice_center d j) (slice_regular b w d j) hn ?_
    (slice_differential hp hj hd) Function.injective_id
  intro a' c' ha' hc' he
  exact slice_separation ht hc hp hw (slice_monotone hs ha') (slice_monotone hs hc') he

end BMSZ.Theory.LeviExtension.Effective
