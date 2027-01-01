import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceBound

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

/-- Power rank bounds put each affine velocity in the orbit tangent space. -/
theorem slice_orbit (ht : T ∈ C.p) (hc : HasColumns T ys)
    (ha : polynomial_velocity (vanishing_set b (signedLocus C T ys)) a) :
    (affine_direction b a).1.val ∈ orbit_directions C T := by
  exact bounded_orbit_velocity ht.1 hc.nilpotent (slice_bound hc) ha

end BMSZ.Theory.LeviExtension.Effective
