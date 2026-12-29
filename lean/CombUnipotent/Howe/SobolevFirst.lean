import CombUnipotent.Howe.SobolevEnergy

/-!
# The first noncompact derivatives

The compact first derivatives and the Hilbert norm bound every
noncompact first derivative, uniformly in the finite set of axes.
The estimate also covers empty compact and split index sets.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
open Theta
variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable {H : Form E} (u : UnitaryForm (fun g ↦ π g) H)

include u in
theorem split_axis_bound (a : CasselmanWallach d π) (j : UnitaryForm.Space H) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x r, 0 ≤ r → ‖j.embed x‖ ≤ r →
      (∀ i, ‖j.embed (derived d w (A.a i) x)‖ ≤ r) →
      ∀ k, ‖j.embed (derived d w (A.p k) x)‖ ≤ L * r := by
  obtain ⟨C,hC,h⟩ := casimir_bound d A w u a j
  let N := Fintype.card (CompactIndex S.space)
  refine ⟨Real.sqrt (C+N),Real.sqrt_nonneg _,fun x r hr hx ha k ↦ ?_⟩
  have hc : (H x (casimir d A w x)).re ≤ C * r^2 := by
    rw [← j.pair]
    apply (Complex.re_le_norm _).trans
    refine (norm_inner_le_norm _ _).trans ?_
    calc
      _ ≤ r * (C * r) := mul_le_mul hx ((h x).trans (mul_le_mul_of_nonneg_left hx hC.le))
        (norm_nonneg _) hr
      _ = C * r^2 := by ring
  have hi : (∑ i, ‖j.embed (derived d w (A.a i) x)‖^2) ≤ N * r^2 := by
    refine (Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (ha i) 2)).trans_eq ?_
    simp [N]
  have hk : ‖j.embed (derived d w (A.p k) x)‖^2 ≤
      ∑ i, ‖j.embed (derived d w (A.p i) x)‖^2 :=
    Finset.single_le_sum (f := fun i ↦ ‖j.embed (derived d w (A.p i) x)‖^2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  rw [casimir_energy d A w u j x] at hc
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),add_mul]
  linarith only [hc,hi,hk]

end BMSZ.Howe.Sobolev
