import CombUnipotent.Analysis.NativeRallisSourceSquares
import CombUnipotent.Analysis.NativeRallisSourceMoments

/-! # A first derivative Hilbert seminorm with a continuous translation estimate -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace SourceNorms
variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] [SeparatingDual ℂ E]
  {π : G →* (E →L[ℂ] E)} {n : ℕ} {D : Fin n → E →L[ℂ] E}

open InducedEstimate

def first (q : Seminorm ℂ E) (D : Fin n → E →L[ℂ] E) : Option (Fin n) → Seminorm ℂ E
  | none => q
  | some i => q.comp (D i).toLinearMap

theorem increase (c : Coordinates G B n) (hs : ∀ x, Continuous fun g ↦ π g x)
    (hd : ∀ j, Generates π (c.d j) (D j)) (q : BMSZ.Howe.Scale.Controlled π)
    (p : Seminorm ℂ E) (e : ∀ x, (p x)^2 = ∑ i, (first q.p D i x)^2) :
    ∃ b : BMSZ.Howe.Scale.Controlled π, b.p = p ∧ q.p ≤ b.p ∧ ∀ x j, q.p (D j x) ≤ b.p x := by
  have hp : Continuous p := sqrt_sum_continuous (p := first q.p D) (by
    rintro (_|i)
    · exact q.cont
    exact q.cont.comp (D i).continuous) e
  have hl (x) : q.p x ≤ p x := sqrt_sum_le (p := first q.p D) e x none
  have hd' (x i) : q.p (D i x) ≤ p x := sqrt_sum_le (p := first q.p D) e x (some i)
  let a (g : G) (i : Fin n) := ∑ j, ‖c.adjoint g⁻¹ (axis i) j‖
  have hn (g) : 0 ≤ ∑ i, a g i := Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let b (g : G) := q.cost g * (1 + ∑ i, a g i)
  have hc : Continuous b := q.continuous.mul
    (continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ
      (fun j _ ↦ (continuous_axis c i j).norm)))
  have hb (g) : 0 < b g := mul_pos (q.pos g) (add_pos_of_pos_of_nonneg one_pos (hn g))
  refine ⟨⟨p,hp,b,hb,hc,?_⟩,rfl,hl,hd'⟩
  intro g x
  let r : Option (Fin n) → ℝ
    | none => q.cost g * p x
    | some i => q.cost g * (a g i * p x)
  have bound (i) : first q.p D i (π g x) ≤ r i := by
    cases i with
    | none => exact (q.bound _ _).trans (mul_le_mul_of_nonneg_left (hl x) (q.pos _).le)
    | some i =>
      change q.p (D i (π g x)) ≤ _
      rw [conjugate_axis c hs hd]
      exact (q.bound _ _).trans (mul_le_mul_of_nonneg_left
        (axis_sum (D := D) q.p _ x (p x) (hd' x)) (q.pos _).le)
  refine (sqrt_sum_bound (p := first q.p D) e _ r bound).trans_eq ?_
  rw [Fintype.sum_option]
  simp only [r,b,← Finset.mul_sum,← Finset.sum_mul]
  ring

end SourceNorms
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
