import CombUnipotent.Analysis.NativeRallisJetAdjoint

/-! # The first derivative seminorm has a continuous translation bound -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace InducedEstimate
variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] [SeparatingDual ℂ E]
  {π : G →* (E →L[ℂ] E)} {n : ℕ} {D : Fin n → E →L[ℂ] E}
  (c : Coordinates G B n)
  (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ j, Generates π (c.d j) (D j))

include hs hd in
theorem derivative_seminorm (q : BMSZ.Howe.Scale.Controlled π) :
    ∃ p : BMSZ.Howe.Scale.Controlled π, ∀ x j, q.p (D j x) ≤ p.p x := by
  let f (i : Fin n) := q.p.comp (D i).toLinearMap
  let p := Finset.univ.sup f
  have hp : Continuous p :=
    Seminorm.continuous_finsetSup fun i _ ↦ q.cont.comp (D i).continuous
  have hle (x i) : q.p (D i x) ≤ p x :=
    Seminorm.le_finset_sup_apply (p := f) (Finset.mem_univ i)
  let a (g : G) (i : Fin n) := ∑ j, ‖c.adjoint g⁻¹ (axis i) j‖
  have ha (g i) : 0 ≤ a g i := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hb (g) : 0 ≤ ∑ i, a g i := Finset.sum_nonneg fun i _ ↦ ha g i
  let b (g : G) := q.cost g * (1 + ∑ i, a g i)
  have hc : Continuous b := q.continuous.mul
    (continuous_const.add (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ
      (fun j _ ↦ (continuous_axis c i j).norm)))
  have hpos (g) : 0 < b g := mul_pos (q.pos g) (add_pos_of_pos_of_nonneg one_pos (hb _))
  refine ⟨⟨p,hp,b,hpos,hc,fun g x ↦ ?_⟩,hle⟩
  apply Seminorm.finset_sup_apply_le (mul_nonneg (hpos g).le (apply_nonneg p x))
  intro i hi
  change q.p (D i (π g x)) ≤ q.cost g * (1 + ∑ i, a g i) * p x
  rw [conjugate_axis c hs hd,mul_assoc]
  refine (q.bound _ _).trans (mul_le_mul_of_nonneg_left ?_ (q.pos g).le)
  refine (axis_sum (D := D) q.p _ x (p x) (hle x)).trans ?_
  exact mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (fun j _ ↦ ha g j) hi).trans
      (le_add_of_nonneg_left zero_le_one)) (apply_nonneg p x)

end InducedEstimate
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
