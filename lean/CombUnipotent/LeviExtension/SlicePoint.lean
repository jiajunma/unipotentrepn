import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceTranslate
import CombUnipotent.LeviExtension.SlicePath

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
    {d : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V}
    {j : End ℂ V →ₗ[ℂ] (C.g × ℂ)}
    {u : α → TrivSqZeroExt ℂ ℂ}

/-- A compact conjugate with the given columns belongs to the signed locus. -/
theorem slice_point (ht : T ∈ C.p)
    (hj : ∀ z : C.g, j z.val = (z, 0))
    (A : End ℂ V) (hA : A ∈ C.p) (h : HasColumns A ys) :
    j (A - T) ∈ signedLocus C T ys := by
  obtain ⟨h₁, h₂⟩ := slice_translate (j := j) ht hj A hA
  change T + (j (A - T)).1.val ∈ C.p ∧ Below (T + (j (A - T)).1.val) ys ∧ (j (A - T)).2 = 0
  refine ⟨?_, ?_, h₂⟩
  · rw [h₁]
    exact hA
  · intro i
    rw [h₁]
    exact (h i).le

end BMSZ.Theory.LeviExtension.Effective
