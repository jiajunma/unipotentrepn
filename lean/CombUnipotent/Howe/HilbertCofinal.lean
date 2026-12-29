import CombUnipotent.Howe.HilbertInputs
import CombUnipotent.Analysis.NativeRallisSourceCompletion
import CombUnipotent.Analysis.NativeRallisSourceMajorant

/-!
# A cofinal family of Hilbert completions

Each continuous seminorm is bounded by a multiple of a Hilbert norm
with the required translation cost.
-/

noncomputable section
namespace BMSZ.Howe.HilbertOrbit
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Analysis.OpenCell.Closure Filter Topology RallisRange.SourceNorms
open Analysis.StarExact.Decay Theory.GoodSobolev
open Theta Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate

theorem cofinal_completion {S : ClassicalGroup} {d : S.CoverData}
    {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    {π : S.G →* (E →L[ℂ] E)}
    (a : CasselmanWallach d π)
    (p : Seminorm ℂ E) (hp : Continuous p) :
    ∃ (Q : Type) (_ : NormedAddCommGroup Q) (_ : InnerProductSpace ℂ Q) (_ : CompleteSpace Q)
        (j : E →L[ℂ] Q), Function.Injective j ∧ DenseRange j ∧ ExactCost π (normA j) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ x, p x ≤ C * ‖j x‖ := by
  have hpoly := a.poly
  have hcount := a.count
  have hsep := a.separated
  have he := a.complete
  rw [IsUniformAddGroup.rightUniformSpace_eq] at he
  obtain ⟨r, hf, hc, hi, C, hC, hb⟩ := majorant a p hp
  obtain ⟨Q, u, i, c, j, hj, hd, eq⟩ := realize_norm hf r.cont hi
  rw [← eq] at hc hb
  exact ⟨Q, u, i, c, j, hj, hd, hc, C, hC, hb⟩

end BMSZ.Howe.HilbertOrbit
