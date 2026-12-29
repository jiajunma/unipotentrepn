import CombUnipotent.Howe.ModerateBounds

/-!
# Recovery of the full differential estimates

Commute an arbitrary generator past each compact generator. The
bracket is another real direction. The first-order comparison
thus suffices for any prescribed seminorm bounded by compact words.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Theta

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable {p : Seminorm ℂ E} {J : Form E}
  (hJ : ∀ x, J x x = ↑((p x)^2)) (hp : Continuous p)
  (hi : ∀ x, p x = 0 → x = 0) (hc : RallisRange.SourceNorms.LocalGrowth d π p)
  (hk : ∀ (k : S.native.K) x, p (π k.val x) = p x)

theorem append {f : E → ℝ} (h : ByWord d A w p f) (i : CompactIndex S.space) :
    ByWord d A w p (fun x ↦ f (generator d A w i x)) := by
  refine Dominated.comp h (generator d A w i) ?_
  rintro _ ⟨l,rfl⟩
  exact ⟨i::l,rfl⟩

variable (a : CasselmanWallach d π)
include a hp hi hc hk hJ

theorem word_derivative (l : List (CompactIndex S.space)) (X : tangentSpace S) :
    ByWord d A w p (fun x ↦ p (word d A w l (WeakAction.operator d w X x))) := by
  have := a.poly
  have := a.separated
  have := Analysis.SectionTen.Moment.separating (X := E)
  induction l generalizing X with
  | nil => exact infinitesimal_control d A w hJ hp hi hc hk a X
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
    refine Dominated.mono (Dominated.add (append d A w (ih X) i) (ih (commutator d Y X)))
      fun x ↦ ?_
    change p (Sobolev.word d A w l (generator d A w i (WeakAction.operator d w X x))) ≤ _
    rw [e,map_add]
    exact map_add_le_add _ _ _

theorem derivative {f : E → ℝ} (h : ByWord d A w p f) (X : tangentSpace S) :
    ByWord d A w p (fun x ↦ f (WeakAction.operator d w X x)) := by
  refine Dominated.transfer h (apply_nonneg p) (WeakAction.operator d w X) ?_
  rintro _ ⟨l,rfl⟩
  exact word_derivative d A w hJ hp hi hc hk a l X

theorem full_control (l : List (tangentSpace S)) :
    ByWord d A w p (fun x ↦ p (allWord d w l x)) := by
  induction l with
  | nil => exact word_small d A w p []
  | cons X l ih => exact derivative d A w hJ hp hi hc hk a ih X

end BMSZ.Howe.Moderate
