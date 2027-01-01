import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SlicePath

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {ys : DualPart}
    {ι α : Type} [Finite ι] [Finite α]
    {b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ)}
    {W : α → MvPolynomial ι ℂ}
    {u : α → TrivSqZeroExt ℂ ℂ}

/-- Cayley displacement is zero at the center. -/
theorem slice_center {T : End ℂ V} (d : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V) (j : End ℂ V →ₗ[ℂ] (C.g × ℂ)) : (signedPath T d j) 0 = 0 := by
  simpa [signedPath] using cayley_path_base d (fun _ ↦ T) j

end BMSZ.Theory.LeviExtension.Effective
