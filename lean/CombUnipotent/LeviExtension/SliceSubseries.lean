import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceSubchart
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

/-- Use the ambient series presentation for the chosen subset. -/
theorem slice_subseries
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (hd : ∀ x, d x ∈ C.k ∧ ⁅d x, T⁆ = x.val)
    (hs : Z ⊆ signedLocus C T ys)
    (hn : near_zero w (fun x ↦ signedPath T d j x ∈ Z)) :
    ∃ g : MvPowerSeries α ℂ ≃ₐ[ℂ] (MvPowerSeries ι ℂ ⧸ Ideal.span ((expand_at_zero ι ℂ) '' (vanishing_set b Z))),
      ∀ i, g (MvPowerSeries.X i) = Ideal.Quotient.mk _ ((expand_at_zero ι ℂ) (W i)) := by
  obtain ⟨g, hg⟩ := slice_subchart ht hc hp hw hj hd hs hn
  obtain ⟨e, he⟩ := polynomial_completion (vanishing_set b Z)
  refine ⟨g.trans e, ?_⟩
  intro i
  rw [AlgEquiv.trans_apply, hg i]
  exact he (W i)

end BMSZ.Theory.LeviExtension.Effective
