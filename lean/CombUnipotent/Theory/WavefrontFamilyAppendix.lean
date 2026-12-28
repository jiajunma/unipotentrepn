import CombUnipotent.Theory.WavefrontFamilyExpansion
import CombUnipotent.Theory.WavefrontSplit

/-! # The projected formula for every presentation of the same top cycle -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

open Isotropic

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {P : Submodule ℂ V} (hp : Isotropic C P)
  {ys : DualPart}

section
variable {s : Kind} (hs : RowType C s 0) (hk : 0 < finrank ℂ P)
  (hd : finrank ℂ (middle C P) = ys.sum) (hc : second ys ≤ finrank ℂ P)

include hs hk hd hc in
/-- Lower terms are permitted. All expansions with this top part
give the same coefficient formula at the target shape. -/
theorem appendix_iff_top (w : Expansion hp ys)
    (n : OrbitCycle C (induceComplex s (finrank ℂ P) ys)) :
    Appendix hp w n ↔ n = hp.orbitMap s ys (top hp w) := by
  refine ⟨top_formula hp hs hk hd hc w,fun h a ha ↦ ?_⟩
  rw [h,top,map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [map_smul,projected_eq hp (w.real j) (w.below j) hd (ha j) hs hk hc]

end

variable (J : ParabolicModel)
  (hk : 0 < finrank ℂ J.P)
  (hd : finrank ℂ (middle J.C J.P) = J.xs.sum)
  (hc : second J.xs ≤ finrank ℂ J.P)

include hk hd hc in
theorem appendix_of_equation (t : WavefrontEquation J) (e : J.Levi)
    (he : J.restriction e ∈ J.source.bounded) (w : Expansion J.hp J.xs)
    (hw : J.source.wf (J.restriction e) = top J.hp w) :
    Appendix J.hp w (J.target.wf (J.normalized e)) := by
  rw [appendix_iff_top J.hp J.hs hk hd hc,← hw]
  exact t e he _ ((J.hp.geometric_rule_iff J.hs hk hc).mpr rfl)

include hk hd hc in
theorem expansion_of_equation (t : WavefrontEquation J) (e : J.Levi)
    (he : J.restriction e ∈ J.source.bounded) :
    ∃ w : Expansion J.hp J.xs, J.source.wf (J.restriction e) = top J.hp w ∧
      Appendix J.hp w (J.target.wf (J.normalized e)) := by
  exact ⟨_,(top_expansion J.hp _).symm,
    appendix_of_equation J hk hd hc t e he _ (top_expansion J.hp _).symm⟩

end WavefrontRow
end BMSZ.Theory
