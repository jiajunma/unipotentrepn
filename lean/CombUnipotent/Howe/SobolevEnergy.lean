import CombUnipotent.Howe.SobolevCasimir

/-!
# Skew derivatives and the two sums of energies

One scalar derivative on each side of the invariant pairing is
enough. No differentiability in the Hilbert completion is assumed.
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

omit [PolynormableSpace ℂ E] [SeparatingDual ℂ E] in
include u in
theorem skew_operator (X : tangentSpace S) (x y : E) :
    H (WeakAction.operator d w X x) y = -H x (WeakAction.operator d w X y) := by
  let p := motion d X
  have hp := direction d X
  let L (z : E) : E →L[ℂ] ℂ :=
    ⟨H z,u.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have eq (t : ℝ) : conj (H y (π (p t) x)) = H x (π (p (-t)) y) := by
    rw [u.hermitian,← u.invariant (p t) x (π (p (-t)) y)]
    have e : π (p t) (π (p (-t)) y) = y := by
      change (π (p t) * π (p (-t))) y = y
      rw [← map_mul,← hp.add,add_neg_cancel,hp.zero,map_one]
      rfl
    exact congrArg (H _) e.symm
  have he := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (WeakAction.operator_test d w X x (L y))
  change HasDerivAt (fun t ↦ conj (H y (π (p t) x))) (conj (H y (WeakAction.operator d w X x))) 0 at he
  simp only [eq,u.hermitian] at he
  have e := (WeakAction.operator_test d w X y (L x)).scomp_of_eq 0
    (hasDerivAt_id' (0 : ℝ)).neg (by simp)
  simp only [neg_smul,one_smul] at e
  exact he.unique e

include u

theorem skew_derived (X : real S.space) (x y : E) :
    H (derived d w X x) y = -H x (derived d w X y) :=
  skew_operator d w u _ x y

theorem square_symmetric (X : real S.space) (x y : E) :
    H (derived d w X (derived d w X x)) y = H x (derived d w X (derived d w X y)) := by
  rw [skew_derived d w u,skew_derived d w u,neg_neg]

theorem casimir_symmetric (x y : E) : H (casimir d A w x) y = H x (casimir d A w y) := by
  simp only [casimir_apply,map_sub,map_sum,LinearMap.sub_apply,LinearMap.sum_apply,
    square_symmetric d w u]

theorem casimir_bound (a : CasselmanWallach d π) (j : UnitaryForm.Space H) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, ‖j.embed (casimir d A w x)‖ ≤ C * ‖j.embed x‖ :=
  symmetric_bound j.embed (casimir d A w)
    (fun x y ↦ by rw [j.pair,j.pair,casimir_symmetric d A w u])
    (casimir_polynomial d A w a)

theorem casimir_energy (j : UnitaryForm.Space H) (x : E) :
    (H x (casimir d A w x)).re =
      (∑ k, ‖j.embed (derived d w (A.p k) x)‖^2) -
      (∑ i, ‖j.embed (derived d w (A.a i) x)‖^2) := by
  have h (X : real S.space) :
      H x (derived d w X (derived d w X x)) = -H (derived d w X x) (derived d w X x) := by
    rw [skew_derived d w u,neg_neg]
  simp only [casimir_apply,map_sub,map_sum,h,Complex.sub_re,Complex.re_sum,Complex.neg_re,
    Finset.sum_neg_distrib,j.norm]
  abel

end BMSZ.Howe.Sobolev
