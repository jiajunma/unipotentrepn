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

/-- Every translated point satisfies the power bounds at the center. -/
theorem slice_bound (hc : HasColumns T ys) (y : C.g × ℂ) (hy : y ∈ signedLocus C T ys) (i : ℕ) :
    powerRank (T + y.1.val) i ≤ powerRank T i := by
  rw [hc i]
  exact hy.2.1 i

end BMSZ.Theory.LeviExtension.Effective
