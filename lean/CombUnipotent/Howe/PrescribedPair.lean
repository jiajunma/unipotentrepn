import CombUnipotent.Howe.PrescribedDual

/-!
# The doubled source in the prescribed completion

The smooth pair uses exactly the specified source map. On a
completion already supporting a smooth pair, the second map is
recovered as well. Both maps are compatible with changes of
isometric coordinates.
-/

noncomputable section
namespace BMSZ.Howe.Prescribed
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Analysis.SectionTen.HarishChandra
open Theta Filter Topology RallisRange.SourceNorms
open scoped Classical InnerProductSpace ComplexConjugate
open Analysis.OpenCell.Closure Theory.GoodIntegral.Directional

variable {A : ClassicalGroup} {d : A.CoverData}
  {E V Q : Type}
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {B : Pairing E V}
  (b : Contragredient d π σ B) {j : E →L[ℂ] Q}
  (hi : Function.Injective j) (hd : DenseRange j) (hc : ExactCost π (normA j))

def pair (hg : Genuine A.native.defining π) : SmoothPair A π σ B :=
  Moderate.smoothPair b hg (form b hi hd hc) hd (dense b hi hd hc) hc

variable (hg : Genuine A.native.defining π)

theorem pair_left (x : E) : (pair b hi hd hc hg).j x = j x := rfl

theorem pair_right (y : V) : (pair b hi hd hc hg).v y = dual b hi hd hc y := rfl

include b in
theorem recover (P : SmoothPair A π σ B) [CompleteSpace P.Q] (h : ExactCost π (normA P.j)) :
    dual b P.injective P.dense h = P.v := dual_eq b _ _ _ P.form

variable {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  {l : E →L[ℂ] R} (hl : Function.Injective l) (he : DenseRange l) (hr : ExactCost π (normA l))

theorem change (U : Q ≃ₗᵢ[ℂ] R) (hu : ∀ x, U (j x) = l x) (y : V) :
    U (dual b hi hd hc y) = dual b hl he hr y := by
  apply ext_inner_right ℂ
  intro u
  refine he.induction_on u ?_ (fun x ↦ ?_)
  · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  rw [← form b hl he hr x y,← hu,U.inner_map_map,← form b hi hd hc x y]

end BMSZ.Howe.Prescribed
