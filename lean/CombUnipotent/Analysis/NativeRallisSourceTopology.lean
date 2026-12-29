import CombUnipotent.Analysis.NativeRallisSourceWord
import CombUnipotent.Analysis.NativeRallisSourceNext

/-! # Recovering the original source topology by compact differentiation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
open Polar.Lie Theory.GoodOscillator Theory.GoodIntegral.Generation
open _root_.BMSZ.Analysis.Positive

variable {A : ClassicalGroup} (d : A.CoverData) (u : CartanAxes A.space A.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E]
  [UniformSpace E] [IsUniformAddGroup E] [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  [FirstCountableTopology E] [CompleteSpace E] [T2Space E]
  {π : A.G →* (E →L[ℂ] E)} (w : WeakAction (S := A) π)
  {p : Seminorm ℂ E}

open OpenCell.Closure

theorem compact_topology (a : CasselmanWallach d π)
    (hq : ∃ q : BMSZ.Howe.Scale.Controlled π, q.p = p)
    (hf : HasForm p) (hi : ∀ x, p x = 0 → x = 0) (hg : LocalGrowth d π p)
    (hT : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, p (casimir d u w x) ≤ K * p x) :
    SmoothTopology (⇑π ∘ A.native.K.subtype) {p | Direction p} p := by
  obtain ⟨q,rfl⟩ := hq
  have h := first_test d u w hf q.cont hg hT
  constructor
  intro r hr
  obtain ⟨b,⟨_,s,c,hc,hs,ht⟩,C,hC,hb⟩ := cofinal
    (P := fun t ↦ HasForm t.p ∧ Tested q.p (axes d u w) t.p)
    a (compact_next d u w a h) q ⟨hf,Tested.base _ _⟩ hi r hr
  let e := s.equivFin
  refine ⟨s.card,fun i ↦ (e.symm i).val,C*c,mul_nonneg hC.le hc,
    fun i ↦ compact_word d u w a.toSmoothModerate (hs _ (e.symm i).prop),?_⟩
  intro x R hR ha
  rw [mul_assoc]
  refine (hb x).trans (mul_le_mul_of_nonneg_left (ht x R hR ?_) hC.le)
  intro T hT
  simpa only [Equiv.symm_apply_apply] using ha (e ⟨T,hT⟩)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
