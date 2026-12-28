import CombUnipotent.Theory.WavefrontAppendix
import CombUnipotent.Theory.WavefrontFrame

/-! # Separating the matrix bound from the wavefront equation -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable (J : ParabolicModel)

/-- Support of normalized induction, with no multiplicity statement. -/
def InductionBound : Prop :=
  ∀ e, J.restriction e ∈ J.source.bounded → J.normalized e ∈ J.target.bounded

/-- The top wavefront identity, with no conclusion about the support
of the graded module. -/
def WavefrontEquation : Prop :=
  ∀ e, J.restriction e ∈ J.source.bounded →
    ∀ F, J.hp.GeometricRule J.s J.xs F →
      J.target.wf (J.normalized e) = F (J.source.wf (J.restriction e))

theorem comparisons_iff :
    J.Barbasch ↔ InductionBound J ∧ WavefrontEquation J :=
  ⟨fun h ↦ ⟨fun e he ↦ (h e he).1,fun e he ↦ (h e he).2⟩,
    fun h e he ↦ ⟨h.1 e he,h.2 e he⟩⟩

/-- Only the projection of the actual source expansion and the
coefficient statement for all its terms are used. -/
theorem equation_of_appendix
    (hk : 0 < finrank ℂ J.P)
    (hd : finrank ℂ (Isotropic.middle J.C J.P) = J.xs.sum)
    (hc : second J.xs ≤ finrank ℂ J.P)
    (h : ∀ e, J.restriction e ∈ J.source.bounded →
      ∃ w : Expansion J.hp J.xs, J.source.wf (J.restriction e) = top J.hp w ∧
        Appendix J.hp w (J.target.wf (J.normalized e))) :
    WavefrontEquation J := by
  intro e he F hF
  obtain ⟨w,hw,ha⟩ := h e he
  rw [(J.hp.geometric_rule_iff J.hs hk hc).mp hF,hw]
  exact top_formula J.hp J.hs hk hd hc w ha

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} {F : A.Family U R s xs q} (u : F.Coordinates k)

/-- The dimension needed for the boundary calculation is read on the
actual middle quotient, including a source of dimension zero. -/
theorem middle_dimension (h : Setup s xs q) :
    finrank ℂ (Isotropic.middle U.space u.split.flag) =
      (DualPart.momentDescent xs (q.1+q.2)).sum := by
  have hd := Weak.dimensions u h
  rw [U.rank,u.size,u.split.rank] at hd
  rw [← (middle_equiv u).finrank_eq,A.rank]
  exact Nat.add_right_cancel hd

end WavefrontRow
end BMSZ.Theory
