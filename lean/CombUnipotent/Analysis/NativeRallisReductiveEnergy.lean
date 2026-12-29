import CombUnipotent.Analysis.NativeRallisReductiveSlope
import CombUnipotent.Analysis.NativeRallisSourceSplit

/-! # Noncompact generators controlled by the compact Laplacian -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.Moment
open BMSZ.Analysis.SectionTen.InductionStep Compact Filter Topology
open ClassicalGroup.RallisRange.SourceNorms
open BMSZ.Analysis.Positive
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} {M : Model G R c} {K : Subgroup G} {d : Geometry M K}
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : G →* (E →L[ℂ] E)} {D : Fin n → E →L[ℂ] E} {p : Seminorm ℂ E}

theorem split_bound (hd : ∀ i, Generates π (M.chart.d i) (D i))
    (hf : HasForm p) (hc : Continuous p) (hg : ExactCost d π p)
    (hT : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, p (casimir c D x) ≤ K * p x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : E) (r : ℝ), p x ≤ r → p (compactSquare c D x) ≤ r →
      ∀ i : c.PAxis, p (D i.val x) ≤ C * r := by
  obtain ⟨J,hj⟩ := hf
  obtain ⟨K,hK,ht⟩ := hT
  let U (i : c.PAxis) := (D i.val).toLinearMap
  obtain ⟨k,hk,hb⟩ := split_sum U hj fun i ↦ diagonal_bound hd hj hc hg i.val
  refine ⟨Real.sqrt (k + 2 + 2*K),Real.sqrt_nonneg _,fun x r hx hy i ↦ ?_⟩
  have he : compactSquare c D x - casimir c D x = ∑ j, U j (U j x) := by
    rw [casimir_apply,sub_sub_cancel]
    rfl
  have hb' := hb x
  rw [← he] at hb'
  have hu := sum_control hj hk hK hx hy (ht x) hb'
  have hr : 0 ≤ r := (apply_nonneg _ _).trans hx
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hr)
  rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ k + 2 + 2*K)]
  exact le_trans (Finset.single_le_sum (f := fun j ↦ (p (U j x))^2)
    (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)) hu

end BMSZ.Analysis.OpenCell.Reductive
