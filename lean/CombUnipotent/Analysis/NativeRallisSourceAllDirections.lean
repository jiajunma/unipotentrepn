import CombUnipotent.Analysis.NativeRallisSourceAxes

/-! # Recovering all first derivatives from compact tests -/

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

theorem first_test (hf : HasForm p) (hc : Continuous p) (hg : LocalGrowth d π p)
    (hT : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, p (casimir d u w x) ≤ K * p x)
    (X : real A.space) :
    Tested p (axes d u w) (fun x ↦ p (infinitesimal d w X x)) := by
  let F := Theta.derived d w
  let r (i) := tracePair A.sig (u.dualAxis i) X
  have h (i) : Tested p (axes d u w) (fun x ↦ p (F (u.axis i) x)) := by
    cases i with
    | inl i => exact compact_test d u w p i
    | inr i => exact split_test d u w hf hc hg hT i
  have he (x : E) : infinitesimal d w X x = ∑ i, (r i:ℂ) • F (u.axis i) x := by
    change F X x = _
    have hh := congrArg F (u.forward X)
    rw [map_sum] at hh
    rw [← hh,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul]; rfl
  simp_rw [he]
  apply Tested.sum_apply (V := fun i x ↦ (r i:ℂ) • F (u.axis i) x)
  intro i
  simp_rw [map_smul_eq_mul]
  exact (h i).mul (norm_nonneg _)

theorem toTangent_surjective (A : ClassicalGroup) : Function.Surjective (toTangent A) := by
  rintro ⟨_,X,hX,rfl⟩
  exact ⟨⟨X,hX⟩,rfl⟩

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
