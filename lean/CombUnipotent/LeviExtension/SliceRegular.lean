import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SliceVariation
import CombUnipotent.LeviExtension.SlicePath

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {C : ClassicalSpace V} {T : End ℂ V} {ys : DualPart}
    {ι α : Type} [Finite ι] [Finite α]
    {a c : ι → TrivSqZeroExt ℂ ℂ}
    {p : C.g × ℂ →ₗ[ℂ] ↥(orbit_directions C T ⊓ C.p)}
    {W : α → MvPolynomial ι ℂ}
    {u : α → TrivSqZeroExt ℂ ℂ}

/-- All ambient coordinates of the centered orbit family are regular. -/
theorem slice_regular
    (b : (C.g × ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (w : ↥(orbit_directions C T ⊓ C.p) ≃ₗ[ℂ] (α → ℂ))
    (d : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V)
    (j : End ℂ V →ₗ[ℂ] (C.g × ℂ))
    (i : ι) :
    BMSZ.Orbit.Eigenflag.regular w (fun x ↦ b (signedPath T d j x) i) := by
  simpa using (slice_variation (w := w) (j := j) (local_point.zero α) (fun _ ↦ rfl) d).regular
    ((LinearMap.proj i).comp b.toLinearMap)

end BMSZ.Theory.LeviExtension.Effective
