import CombUnipotent.LeviExtension.EffectivePunctured
import CombUnipotent.LeviExtension.WittPunctured
import CombUnipotent.LeviExtension.EffectiveWitt

/-! # The conjugated grading belongs to U and is annihilated by l -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module
open scoped TensorProduct
open BMSZ.Orbit BMSZ.Orbit.Isotropic BMSZ.AC LaurentPolynomial
open ClassicalSpace ClassicalSpace.PolarOrbit CompactBase
open Analysis.SectionTen.Moment

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {Q : ClassicalSpace V} {E : Submodule ℂ V} (hE : Isotropic Q E) (s : Cover G Q)

/-- The conjugated grading belongs to U and is annihilated by l. -/
theorem witt_cartan_grading (U : Submodule ℂ (End ℂ V)) (hU : Q.p ≤ U) (l : Coordinate V) (hl : ∀ x : ↥U, l (x : End ℂ V) = 0) (g : G) : l ((s.rep g).conj (grading hE)) = 0 := by
  have hgrade : grading hE ∈ Q.p := grading_cartan hE
  have hconj : (s.rep g).conj (grading hE) ∈ Q.p := Q.conj_mem_p (s.compact g) hgrade
  exact hl ⟨(s.rep g).conj (grading hE), hU hconj⟩

end BMSZ.Theory.LeviExtension.Effective
