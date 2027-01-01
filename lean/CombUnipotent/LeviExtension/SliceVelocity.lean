import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceOrbit
import CombUnipotent.LeviExtension.SliceNegative
import CombUnipotent.LeviExtension.SliceTime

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

/-- The reduced signed velocity lies in the signed orbit tangent space and has zero time. -/
theorem slice_velocity
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (ha : polynomial_velocity (vanishing_set b (signedLocus C T ys)) a) :
    (affine_direction b a).1.val ∈ (orbit_directions C T ⊓ C.p : Submodule ℂ (End ℂ V)) ∧ (affine_direction b a).2 = 0 := by
  exact ⟨⟨slice_orbit ht hc ha, slice_negative ht ha⟩, slice_time ha⟩

end BMSZ.Theory.LeviExtension.Effective
