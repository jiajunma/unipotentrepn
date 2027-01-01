import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceInjective
import CombUnipotent.LeviExtension.SliceVelocity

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

/-- Orbit coordinates separate all centered dual points of the signed support. -/
theorem slice_separation
    (ht : T ∈ C.p)
    (hc : HasColumns T ys)
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (hw : linear_model b w p W)
    (ha : polynomial_velocity (vanishing_set b (signedLocus C T ys)) a)
    (hb : polynomial_velocity (vanishing_set b (signedLocus C T ys)) c)
    (he : ∀ i, MvPolynomial.aeval a (W i) = MvPolynomial.aeval c (W i)) :
    a = c := by
  apply affine_direction_injective (e := b) ha.1 hb.1
  apply slice_injective hp
  · exact slice_velocity ht hc ha
  · exact slice_velocity ht hc hb
  · exact hw.projected ha.1 hb.1 he

end BMSZ.Theory.LeviExtension.Effective
