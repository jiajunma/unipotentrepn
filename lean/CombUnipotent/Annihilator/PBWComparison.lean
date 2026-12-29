import CombUnipotent.Annihilator.PBW
import CombUnipotent.Theory.MixedBoundProjectedVariety

/-! # Comparison with the graded module support used by the packet construction -/

noncomputable section

namespace BMSZ.Counting.Continuation.AV.PBW
open BMSZ.Theory.MixedBound BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Module
open scoped Classical

variable {R 𝔤 : Type} [Ring R] [Algebra ℂ R] [AddCommGroup 𝔤] [Module ℂ 𝔤] (P : PBW 𝔤 R)

/-- In the two-sided case the support is exactly the existing graded support
on evaluation points, pulled back along the presentation of degree one. -/
theorem variety_iff (I : TwoSidedIdeal R) (ξ : Dual ℂ 𝔤) :
    ξ ∈ P.variety I ↔ ∃ ell : Dual ℂ P.filt.V, ell.comp P.gen = ξ ∧
      evaluation P.filt (ell.comp (coordinates P.filt).choose) ∈
        Module.support (Poly P.filt.V) (graded_module P.filt I) := by
  simp only [support_iff, variety, support, zeroes, Set.mem_setOf_eq]
  refine exists_congr fun l ↦ and_congr_right fun _ ↦ ?_
  apply forall_congr'
  intro p
  refine imp_congr ?_ Iff.rfl
  exact (Submodule.Quotient.mk_eq_zero ((graded_ideal P.filt I.asIdeal).restrictScalars ℂ)
    (x := p • identity_symbol P.filt)).symm

end BMSZ.Counting.Continuation.AV.PBW
