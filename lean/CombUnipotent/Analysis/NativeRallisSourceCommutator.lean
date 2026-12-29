import CombUnipotent.Theory.GoodOscillatorBracket
import CombUnipotent.Analysis.NativeRallisSourceAllDirections

/-! # Commuting a first derivative through compact differential words -/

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
  {π : A.G →* (E →L[ℂ] E)} (w : WeakAction (S := A) π)
  {p : Seminorm ℂ E}

theorem axis_commutator (i : CompactIndex A.space) (X : real A.space) :
    ∃ Y : real A.space, ∀ x, axes d u w i (infinitesimal d w X x) =
      infinitesimal d w X (axes d u w i x) + infinitesimal d w Y x := by
  let Z := toTangent A (u.a i)
  obtain ⟨Y,hY⟩ := toTangent_surjective A (commutator d Z (toTangent A X))
  refine ⟨Y,fun x ↦ ?_⟩
  have he := WeakAction.bracket d w Z (toTangent A X) x
  rw [← hY] at he
  change WeakAction.operator d w Z (WeakAction.operator d w (toTangent A X) x) =
    _ + WeakAction.operator d w (toTangent A Y) x
  rw [he]
  exact (add_sub_cancel _ _).symm

theorem product_test (h : ∀ X, Tested p (axes d u w) (fun x ↦ p (infinitesimal d w X x)))
    {T : E →L[ℂ] E} (hT : CompactProduct (axes d u w) T) (X : real A.space) :
    Tested p (axes d u w) (fun x ↦ p (T (infinitesimal d w X x))) := by
  induction hT generalizing X with
  | id => exact h X
  | @step T ht i ih =>
    obtain ⟨Y,hy⟩ := axis_commutator d u w i X
    refine (((ih X).pre i).add (ih Y)).mono fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply,hy,map_add]
    exact map_add_le_add p _ _

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
