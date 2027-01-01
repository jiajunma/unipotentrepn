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

/-- The parameter derivative vanishes on the reduced central support. -/
theorem slice_time (ha : polynomial_velocity (vanishing_set b (signedLocus C T ys)) a) : (affine_direction b a).2 = 0 := by
  have hlin := vector_value.linear b ha.1 (LinearMap.snd ℂ (↥C.g) ℂ)
  exact hlin.zero_on ha fun y hy => hy.2.2

end BMSZ.Theory.LeviExtension.Effective
