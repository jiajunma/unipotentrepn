import CombUnipotent.Analysis.NativeRallisSourceAxes

/-! # Compact words for the original one-parameter subgroups -/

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

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] [FirstCountableTopology E]
  [CompleteSpace E] [T2Space E] in
theorem weak_on (a : SmoothModerate A π) : WeakOn (⇑π) {p | Direction p} :=
  fun p hp x L ↦ (a.smooth p hp x L).of_le (by simp)

theorem motion_derivative (a : SmoothModerate A π) (X : real A.space) (x : E) :
    Tendsto (delta (fun t ↦ π (motion d (toTangent A X) t) x)) atTop
      (𝓝 (infinitesimal d w X x)) := by
  let Y := toTangent A X
  have hp := direction d Y
  have hs := weak_on a (motion d Y) hp
  obtain ⟨T,hT⟩ := hs.derivative
  have he : infinitesimal d w X x = T x := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
    intro L
    have hd := direction_derivative (σ := π) hp hs hT x L 0
    rw [hp.zero,map_one,one_apply_eq_self] at hd
    exact (WeakAction.operator_test d w Y x L).unique hd
  rw [he]
  exact hT x

theorem compact_word (a : SmoothModerate A π) {T : E →L[ℂ] E}
    (hT : CompactProduct (axes d u w) T) :
    Word (⇑π ∘ A.native.K.subtype) {p | Direction p} T := by
  induction hT with
  | id => exact .identity
  | step _ i ih =>
    exact .comp ih (.derivative (p := Theta.compactLine d u i)
      (Theta.line_direction d u i) (motion_derivative d w a (u.a i)))

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
