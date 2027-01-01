import CombUnipotent.LeviExtension.SliceLocus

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

/-- Every translated displacement belongs to the negative eigenspace. -/
theorem slice_member (ht : T ∈ C.p) (y : C.g × ℂ) (hy : y ∈ signedLocus C T ys) : y.1.val ∈ C.p := by
  simpa only [add_sub_cancel_left] using C.p.sub_mem hy.1 ht

end BMSZ.Theory.LeviExtension.Effective
