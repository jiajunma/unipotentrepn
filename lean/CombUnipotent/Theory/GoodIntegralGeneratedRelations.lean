import CombUnipotent.Theory.GoodIntegralGeneratedCartan

/-! # Conjugation and bracket bounds on a compact span -/

noncomputable section
namespace BMSZ.Theory.GoodIntegral.Generation
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Module MeasureTheory QuotientDual
open scoped Classical
open GoodOscillator Analysis.Polar.Lie Analysis.OpenCell.Compact
open Analysis.Positive.ClassicalRoots.Native.Extension
open Analysis.SectionTen.Moment.Fock.Schrodinger
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} (a : S.CoverData) {E : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable [T2Space E]

theorem relations : Relations S.native.K.subtype π (derivative a w).act where
  invariant R h f k x hx := by
    let d := derivative a w
    let M := rise d.act R
    have he : M ≤ M.comap (π k.val).toLinearMap := by
      refine rise_le ?_ ?_
      · intro z hz
        change π k.val z ∈ M
        exact Submodule.mem_sup_left (h k z hz)
      intro b y hy
      change π k.val (d.act b y) ∈ M
      rw [Moment.Differential.act_apply,map_sum]
      apply M.sum_mem
      intro i _
      rw [map_smul]
      apply M.smul_mem
      change π k.val (WeakAction.operator a w (axis i) y) ∈ M
      rw [← WeakAction.conjugate]
      exact tangent_operator a w _ h f (h k y hy)
    exact he hx
  bracket R h f b c x hx := by
    let d := derivative a w
    let M := rise d.act R
    have hop (i j) :
        d.atLine i (d.atLine j x) - d.atLine j (d.atLine i x) ∈ M := by
      have hh := tangent_operator a w (commutator a (axis i) (axis j)) h f hx
      rw [WeakAction.bracket] at hh
      exact hh
    have hb (i) : d.atLine i (d.act c x) - d.act c (d.atLine i x) ∈ M := by
      rw [d.act_apply c x,d.act_apply c (d.atLine i x),map_sum,← Finset.sum_sub_distrib]
      apply M.sum_mem
      intro j _
      rw [map_smul,← smul_sub]
      exact M.smul_mem _ (hop i j)
    change d.act b (d.act c x) - d.act c (d.act b x) ∈ M
    rw [d.act_apply b (d.act c x),d.act_apply b x,map_sum,← Finset.sum_sub_distrib]
    apply M.sum_mem
    intro i _
    rw [map_smul,← smul_sub]
    exact M.smul_mem _ (hb i)

end BMSZ.Theory.GoodIntegral.Generation
