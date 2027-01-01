import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceMember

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

/-- The signed displacement has zero image in the quotient by the negative eigenspace. -/
theorem slice_quotient (ht : T ∈ C.p)
    (ha : polynomial_velocity (vanishing_set b (signedLocus C T ys)) a) :
    C.p.mkQ (affine_direction b a).1.val = 0 := by
  let l := C.p.mkQ.comp (C.g.subtype.comp (LinearMap.fst ℂ (↥C.g) ℂ))
  change l (affine_direction b a) = 0
  apply (vector_value.linear b ha.1 l).zero_on ha
  intro y hy
  change C.p.mkQ y.1.val = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero C.p]
  exact slice_member ht y hy

end BMSZ.Theory.LeviExtension.Effective
