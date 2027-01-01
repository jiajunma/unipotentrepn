import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceQuotient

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

/-- Every affine velocity of the central support lies in the negative eigenspace. -/
theorem slice_negative (ht : T ∈ C.p)
    (ha : polynomial_velocity (vanishing_set b (signedLocus C T ys)) a) :
    (affine_direction b a).1.val ∈ C.p := by
  exact (Submodule.Quotient.mk_eq_zero C.p).mp (slice_quotient ht ha)

end BMSZ.Theory.LeviExtension.Effective
