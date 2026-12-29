import CombUnipotent.Howe.PrescribedOperator

/-!
# Domination by one power in the prescribed norm

The order can depend on the test seminorm and may be zero.
Only compact invariance is used to pass from words to powers.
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

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable {p : Seminorm ℂ E} (hp : Continuous p) (hf : HasForm p)
  (hi : ∀ x, p x = 0 → x = 0) (hk : ∀ (k : S.native.K) x, p (π k.val x) = p x)
  (a : CasselmanWallach d π)

include a hp hf hi hk

theorem word_le (l : List (CompactIndex S.space)) (x : E) (n : ℕ) (h : l.length ≤ n) :
    p (Sobolev.word d A w l x) ≤ p ((elliptic d A w ^ n) x) := by
  have := a.poly
  have := a.count
  have := a.separated
  have he := a.complete
  rw [IsUniformAddGroup.rightUniformSpace_eq] at he
  have := Analysis.SectionTen.Moment.separating (X := E)
  obtain ⟨J,hJ⟩ := hf
  have hs := Moderate.compact_skew d A w hJ hp hi hk
  have hw := word_bound hJ hs (elliptic_commutes d A w) l.reverse x
  rw [← Moderate.word_run d A w,List.reverse_reverse,List.length_reverse] at hw
  exact hw.trans (monotone hJ hs x h)

theorem power_bound (hc : ExactCost π p) (q : Seminorm ℂ E) (hq : Continuous q) :
    ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x, q x ≤ C * p ((elliptic d A w ^ m) x) := by
  obtain ⟨r,rfl⟩ := hc.controlled hp
  obtain ⟨s,C,hC,hs,he⟩ := Moderate.compact_bound d A w a r hf hi
    (local_of_exact d hc) hk q hq
  have hw : ∀ T ∈ s, ∃ l, Sobolev.word d A w l = T := hs
  choose! L hL using hw
  refine ⟨s.sup fun T ↦ (L T).length,C,hC,fun x ↦ he x _ (apply_nonneg _ _) ?_⟩
  intro T hT
  exact (congrArg (fun P : E →L[ℂ] E ↦ r.p (P x)) (hL T hT).symm).le.trans
    (word_le d A w hp hf hi hk a _ x _ (Finset.le_sup (f := fun T ↦ (L T).length) hT))

end BMSZ.Howe.Prescribed
