import CombUnipotent.LeviExtension.SliceLocus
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
    {u : α → TrivSqZeroExt ℂ ℂ}

/-- The variation of the centered orbit family is the projected bracket. -/
theorem slice_variation (hu : local_point u)
    (hz : ∀ i, (u i).fst = 0)
    {j : End ℂ V →ₗ[ℂ] (C.g × ℂ)}
    (d : ↥(orbit_directions C T ⊓ C.p) →ₗ[ℂ] End ℂ V) :
    variation w u (signedPath T d j) (j (⁅d (affine_direction w u), T⁆ + 0)) := by
  exact cayley_path_image (e := w) (d := d) (N := fun _ ↦ T) (a := u)
    (A := (0 : End ℂ V)) hu hz (variation.const w u T) j

end BMSZ.Theory.LeviExtension.Effective
