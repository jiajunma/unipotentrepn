import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceRead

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

/-- The projection separates the signed linear slice. -/
theorem slice_injective
    (hp : ∀ x : ↥(orbit_directions C T ⊓ C.p), p (⟨x.val, x.prop.2.1⟩, 0) = x)
    (x y : C.g × ℂ)
    (hx : x.1.val ∈ (orbit_directions C T ⊓ C.p : Submodule ℂ (End ℂ V)) ∧ x.2 = 0)
    (hy : y.1.val ∈ (orbit_directions C T ⊓ C.p : Submodule ℂ (End ℂ V)) ∧ y.2 = 0)
    (h : p x = p y) :
    x = y := by
  apply Prod.ext
  · apply Subtype.ext
    rw [← slice_read hp x hx.1 hx.2, ← slice_read hp y hy.1 hy.2, h]
  · exact hx.2.trans hy.2.symm

end BMSZ.Theory.LeviExtension.Effective
