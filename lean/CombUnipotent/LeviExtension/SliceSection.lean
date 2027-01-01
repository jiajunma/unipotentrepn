import CombUnipotent.LeviExtension.SliceLocus
import CombUnipotent.LeviExtension.SlicePath

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.Eigenflag BMSZ.Analysis.SectionTen.Moment
open scoped Classical
open LinearMap (ker_eq_bot)
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Extend the zero-time inclusion to all endomorphisms. -/
theorem slice_section (C : ClassicalSpace V) :
    ∃ j : End ℂ V →ₗ[ℂ] (C.g × ℂ), ∀ z : C.g, j z.val = (z, 0) := by
  obtain ⟨r, hr⟩ := C.g.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr C.g.subtype_injective)
  have he (x : C.g) : r x = x := DFunLike.congr_fun hr x
  refine ⟨r.prod (0 : End ℂ V →ₗ[ℂ] ℂ), fun z => ?_⟩
  apply Prod.ext
  · exact he z
  · rfl

end BMSZ.Theory.LeviExtension.Effective
