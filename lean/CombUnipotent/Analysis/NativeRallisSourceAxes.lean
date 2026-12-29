import CombUnipotent.Analysis.NativeRallisSourceFinite

/-! # First derivative estimates in the two Cartan summands -/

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

def axes (i : CompactIndex A.space) : E →L[ℂ] E :=
  infinitesimal d w (u.a i)

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] in
theorem compact_test (p : Seminorm ℂ E) (i : CompactIndex A.space) :
    Tested p (axes d u w) (fun x ↦ p (infinitesimal d w (u.a i) x)) :=
  (Tested.base p (axes d u w)).pre i

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] in
theorem laplace_test (p : Seminorm ℂ E) :
    Tested p (axes d u w) (fun x ↦ p (compactSquare d u w x)) :=
  Tested.sum_apply (V := fun i x ↦ axes d u w i (axes d u w i x))
    fun i ↦ (compact_test d u w p i).pre i

theorem split_test (hf : HasForm p) (hc : Continuous p) (hg : LocalGrowth d π p)
    (hT : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, p (casimir d u w x) ≤ K * p x)
    (i : SplitIndex A.space) :
    Tested p (axes d u w) (fun x ↦ p (infinitesimal d w (u.p i) x)) := by
  obtain ⟨C,hC,hb⟩ := split_bound d u w hf hc hg hT
  refine (((Tested.base p (axes d u w)).add (laplace_test d u w p)).mul hC).mono
    fun x ↦ hb x _ ?_ ?_ i
  · exact le_add_of_nonneg_right (apply_nonneg _ _)
  exact le_add_of_nonneg_left (apply_nonneg _ _)

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
