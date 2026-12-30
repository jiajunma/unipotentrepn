import CombUnipotent.Analysis.IntegralGoodFibre

noncomputable section
namespace BMSZ.AC.Rees
open Module BMSZ.Orbit Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open scoped Classical

variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (I : Ideal R) (f : M →ₗ[R] N)

/-- An ideal multiple maps into the corresponding multiple of the target. -/
theorem multiple_map_le : Submodule.map f (multiple M I) ≤ multiple N I := by
  unfold multiple
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

end BMSZ.AC.Rees
