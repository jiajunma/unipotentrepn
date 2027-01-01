import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceChart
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

/-- Signed orbit coordinates in the quotient of the ambient power series ring. -/
theorem slice_expansion
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W) :
    ∃ g : MvPowerSeries α ℂ ≃ₐ[ℂ] (MvPowerSeries ι ℂ ⧸ Ideal.span ((expand_at_zero ι ℂ) '' (vanishing_set b (signedLocus C T ys)))),
      ∀ i, g (MvPowerSeries.X i) = Ideal.Quotient.mk _ ((expand_at_zero ι ℂ) (W i)) := by
  obtain ⟨g, hg⟩ := slice_chart ht hc hp hw
  obtain ⟨e, he⟩ := polynomial_completion (vanishing_set b (signedLocus C T ys))
  refine ⟨g.trans e, ?_⟩
  intro i
  rw [AlgEquiv.trans_apply, hg i]
  exact he (W i)

end BMSZ.Theory.LeviExtension.Effective
