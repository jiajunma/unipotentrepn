import CombUnipotent.Howe.ModerateDual
import CombUnipotent.Analysis.NativeRallisSource

/-!
# The doubled source for any common exact-cost realization

Once the given pairing is realized in a common inner product
space, only the exact translation bound on the first embedding
and density on both sides are required.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Analysis.OpenCell.Closure RallisRange.SourceNorms Theory.GoodIntegral.Directional

variable {A : ClassicalGroup} {d : A.CoverData}
  {E V Q : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {B : Pairing E V}
  {j : E →L[ℂ] Q} {v : V →L⋆[ℂ] Q}
  (b : Contragredient d π σ B) (h : ∀ x y, B x y = ⟪v y,j x⟫_ℂ)
  (hd : DenseRange j) (hc : ExactCost π (normA j))

def smoothPair (b : Contragredient d π σ B) (hg : Genuine A.native.defining π)
    (h : ∀ x y, B x y = ⟪v y,j x⟫_ℂ) (hd : DenseRange j) (hv : DenseRange v)
    (hc : ExactCost π (normA j)) : SmoothPair A π σ B where
  genuine := hg
  paired := b.pairing
  strong := b.left.strong
  dualStrong := b.right.strong
  moderate := b.left.growth
  dualModerate := b.right.growth
  admissible := b.right.admissible
  weak := weak_directions b.left
  dualWeak := weak_directions b.right
  Q := Q
  j := j
  v := v
  form := h
  injective := left_injective b h
  dualInjective := right_injective b h
  dense := hd
  dualDense := hv
  isometry := hc.isometry
  smooth := left_topology b h hc
  dualSmooth := right_topology b h hd hc

variable (hg : Genuine A.native.defining π) (hv : DenseRange v)

theorem smoothPair_left (x : E) : (smoothPair b hg h hd hv hc).j x = j x := rfl

theorem smoothPair_right (y : V) : (smoothPair b hg h hd hv hc).v y = v y := rfl

end BMSZ.Howe.Moderate
