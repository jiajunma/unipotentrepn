import CombUnipotent.Howe.SobolevAxes
import CombUnipotent.Theory.GoodOscillatorBracket

/-!
# Moving a general derivative through compact words

For a word applied to a derivative, move the derivative one place
to the left. The bracket gives a second term with one fewer compact
factor. Both terms therefore reduce to the first-order estimate.
-/

noncomputable section
namespace BMSZ.Howe.Sobolev
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open scoped Classical InnerProductSpace ComplexConjugate
variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [PolynormableSpace ℂ E] [SeparatingDual ℂ E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable {H : Form E} (j : UnitaryForm.Space H)
variable (a : CasselmanWallach d π) (u : UnitaryForm (fun g ↦ π g) H)
include a u

theorem word_operator_bound (l : List (CompactIndex S.space)) (X : tangentSpace S) :
    ByCompact d A w j (fun x ↦ ‖j.embed (word d A w l (WeakAction.operator d w X x))‖) := by
  induction l generalizing X with
  | nil => exact operator_bound d A w j a u X
  | cons i l ih =>
    let Y := toTangent S (A.a i)
    have e (x : E) :
        generator d A w i (WeakAction.operator d w X x) =
          WeakAction.operator d w X (generator d A w i x) +
            WeakAction.operator d w (commutator d Y X) x := by
      rw [WeakAction.bracket]
      change WeakAction.operator d w Y (WeakAction.operator d w X x) =
        WeakAction.operator d w X (WeakAction.operator d w Y x) + _
      abel
    have b := append_bound d A w j (ih X) i
    refine Dominated.mono (Dominated.add b (ih (commutator d Y X))) fun x ↦ ?_
    rw [word,ContinuousLinearMap.comp_apply,e,map_add,map_add]
    exact norm_add_le _ _

theorem differentiate {f : E → ℝ} (h : ByCompact d A w j f) (X : tangentSpace S) :
    ByCompact d A w j (fun x ↦ f (WeakAction.operator d w X x)) := by
  refine Dominated.transfer h (fun _ ↦ norm_nonneg _) (WeakAction.operator d w X) ?_
  rintro _ ⟨l,rfl⟩
  exact word_operator_bound d A w j a u l X

def allWord (d : S.CoverData) (w : WeakAction (S := S) π) :
    List (tangentSpace S) → (E →L[ℂ] E)
  | [] => ContinuousLinearMap.id ℂ E
  | X::l => (allWord d w l).comp (WeakAction.operator d w X)

theorem allWord_bound (l : List (tangentSpace S)) :
    ByCompact d A w j (fun x ↦ ‖j.embed (allWord d w l x)‖) := by
  induction l with
  | nil => exact empty_bound d A w j
  | cons X l ih => exact differentiate d A w j a u ih X

end BMSZ.Howe.Sobolev
