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

/-- The signed projection recovers the endomorphism component. -/
theorem slice_read
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (y : C.g × ℂ)
    (hy : y.1.val ∈ (orbit_directions C T ⊓ C.p : Submodule ℂ (End ℂ V)))
    (hz : y.2 = 0) :
    (p y).val = y.1.val := by
  rcases y with ⟨z, t⟩
  change t = 0 at hz
  subst t
  exact congrArg (fun x : ↥(orbit_directions C T ⊓ C.p) ↦ x.val) (hp ⟨z.val, hy⟩)

end BMSZ.Theory.LeviExtension.Effective
