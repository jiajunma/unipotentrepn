import CombUnipotent.Howe.HilbertJoint

/-!
# The bounded action in the prescribed norm

The very same exponent works after completion. Only the restriction
to the maximal compact subgroup needs to preserve the inner product.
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

variable {S : ClassicalGroup} {d : S.CoverData}
  {E Q : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {π : S.G →* (E →L[ℂ] E)} {j : E →L[ℂ] Q}
  (a : CasselmanWallach d π) (hi : Function.Injective j) (hd : DenseRange j)
  (hc : ExactCost π (normA j))

include hd hc

theorem exists_action : ∃! U : S.G →* (Q →L[ℂ] Q), Extends π j U := by
  obtain ⟨m,hm⟩ := hc
  exact exists_extension hd fun g ↦ ⟨_,hm g⟩

def action : S.G →* (Q →L[ℂ] Q) := (exists_action hd hc).exists.choose

theorem extends_action : Extends π j (action hd hc) := (exists_action hd hc).exists.choose_spec

include a in
theorem continuous_action : Continuous (fun u : S.G × Q ↦ action hd hc u.1 u.2) := by
  obtain ⟨r,hr⟩ := hc.controlled j.continuous.norm
  exact Extends.joint hd (extends_action hd hc) a.strong r hr

theorem exponent (m : ℕ) (h : ∀ g x, ‖j (π g x)‖ ≤ (factor S g)^m * ‖j x‖)
    (g : S.G) : ‖action hd hc g‖ ≤ (factor S g)^m :=
  ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (zero_le_one.trans (factor_one _)) _)
    (Extends.bound hd (extends_action hd hc) g (h g))

theorem compact_inner (k : S.native.K) (x y : Q) :
    ⟪action hd hc k.val x, action hd hc k.val y⟫_ℂ = ⟪x,y⟫_ℂ :=
  Extends.inner hd (extends_action hd hc) k.val (hc.isometry k) x y

end BMSZ.Howe.HilbertOrbit
