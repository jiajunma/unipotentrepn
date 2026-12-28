import CombUnipotent.Theory.MixedIntegralCovered
import CombUnipotent.Theory.MixedParameterAtMatrix

/-! # The prescribed matrix sections on the original compact subgroup -/

noncomputable section

namespace BMSZ.Theory
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open scoped Classical

open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped ComplexConjugate

open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open Analysis (pureTensor CompletedTensor)
open MeasureTheory InducedUnitary
open MixedIntegral

namespace MixedParameter
namespace Flag
open Module

variable {T : Tower} {C : Charts T} {s : Kind} {z w : Signs} {S R : Stage}
  {P : Submodule ℂ S.V} {hp : Isotropic S.space P} {L : A.Linear}
  {o : hp.adapted.space.gradingSignature = R.signs}
  {e : L.quaternionic = quaternionic S.sig.kind} {n : finrank ℂ P = L.rows.sum}
  {c : S.toClassicalGroup.CoverData} {d : R.toClassicalGroup.CoverData}
  {F : GLUnitary.Family L} {u : Position C S s z} {v : Position C R s w}
  {A : Integration u P} {Z : L.model.U × C.Unip R.rows s w → Action (T.G s z)}

namespace AtMatrix
variable (a : AtMatrix hp o e n c d F u v A Z) (x : L.model.U × C.Unip R.rows s w)

/-- Evaluate the given sections, forgetting only the action on vectors
of the genuine linear factor in case M. -/
def values (z : (Z x).V) (k : compactGroup u) :
    CompletedTensor (F.rep x.1).V (T.rep s w x.2.val).V := by
  cases a with
  | plain _ m => exact (m x).model.realize z k
  | covered hr _ m => exact MixedIntegral.forget hr _ _ ((m x).model.realize z k)

variable (B : MixedIntegral.Metric (F.rep x.1)) (D : MixedIntegral.Metric (T.rep s w x.2.val))

def integrand (z t : (Z x).V) (k : compactGroup u) : ℂ :=
  (B.product D).form.B (a.values x z k) (a.values x t k)

set_option maxHeartbeats 900000 in
theorem compact_integral (h : (Z x).Simple) :
    ∃ Q : MixedIntegral.Metric (Z x), ∀ z t,
      Integrable (a.integrand x B D z t) Measure.haar ∧
      Q.form.B z t = ∫ k, a.integrand x B D z t k ∂Measure.haar := by
  cases a with
  | plain _ m =>
    let R := (m x).model.sections.picture
    exact ⟨outer R B D h (k := 1) (m x).values,
      MixedIntegral.integral R B D h (k := 1) (m x).values⟩
  | covered hr l m =>
    let R := (m x).model.sections.cover.picture
    refine ⟨outer R (B.covered hr) D h (k := 1) (m x).values,fun z t ↦ ?_⟩
    have E : (AtMatrix.covered hr l m (e := e)).integrand x B D z t =
        fun k ↦ ((B.covered hr).product D).form.B (R.eval k z) (R.eval k t) :=
      funext fun k ↦ (B.same_product hr D (R.eval k z) (R.eval k t)).symm
    rw [E]
    exact MixedIntegral.integral R (B.covered hr) D h (k := 1) (m x).values z t

end AtMatrix
end Flag
end MixedParameter

end BMSZ.Theory
