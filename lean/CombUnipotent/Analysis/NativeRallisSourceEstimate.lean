import CombUnipotent.Analysis.NativeRallisSourceSplit

/-! # Control of split derivatives by the compact Laplacian -/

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

def compactSquare (x : E) : E :=
  ∑ i, infinitesimal d w (u.a i) (infinitesimal d w (u.a i) x)

theorem split_bound (hf : HasForm p) (hc : Continuous p) (hg : LocalGrowth d π p)
    (hT : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, p (casimir d u w x) ≤ K * p x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : E) (r : ℝ), p x ≤ r → p (compactSquare d u w x) ≤ r →
      ∀ i, p (infinitesimal d w (u.p i) x) ≤ C * r := by
  obtain ⟨J,hj⟩ := hf
  obtain ⟨K,hK,ht⟩ := hT
  let D (i) := (infinitesimal d w (u.p i)).toLinearMap
  obtain ⟨k,hk,hb⟩ := split_sum D hj fun i ↦ diagonal_bound d w hj hc hg (u.p i)
  refine ⟨Real.sqrt (k + 2 + 2*K),Real.sqrt_nonneg _,fun x r hx hy i ↦ ?_⟩
  have he : compactSquare d u w x - casimir d u w x = ∑ j, D j (D j x) := by
    rw [casimir_apply,compactSquare,sub_sub_cancel]
    rfl
  have hb' := hb x
  rw [← he] at hb'
  have hu := sum_control hj hk hK hx hy (ht x) hb'
  have hr : 0 ≤ r := (apply_nonneg _ _).trans hx
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hr)
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ k + 2 + 2*K)]
  exact le_trans (Finset.single_le_sum (f := fun j ↦ (p (D j x))^2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)) hu

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
