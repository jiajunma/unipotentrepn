import CombUnipotent.Howe.ModerateAxes

/-!
# Compact word estimates for an exact-cost Hilbert norm

The compact word reduction uses the actual trace Casimir and its
monic identity on a finite length representation. No bound on this
operator in the chosen norm is a hypothesis.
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

def ByWord (p : Seminorm ℂ E) (f : E → ℝ) : Prop :=
  Dominated (fun T ↦ T ∈ Set.range (word d A w)) p f

theorem word_small (p : Seminorm ℂ E) (l : List (CompactIndex S.space)) :
    ByWord d A w p (fun x ↦ p (word d A w l x)) :=
  Dominated.single (T := word d A w l) ⟨l,rfl⟩

variable [PolynormableSpace ℂ E] [SeparatingDual ℂ E]

theorem word_run (l : List (CompactIndex S.space)) (x : E) :
    word d A w l.reverse x = run (fun i ↦ derived d w (A.a i)) l x := by
  rw [CompactJet.reverse_word,List.reverse_reverse]
  induction l with
  | nil => rfl
  | cons i l ih => exact congrArg (generator d A w i) ih

variable (a : CasselmanWallach d π)
include a hp hi hc hk hJ

theorem split_control (k : SplitIndex S.space) :
    ByWord d A w p (fun x ↦ p (derived d w (A.p k) x)) := by
  obtain ⟨s,C,hC,hs,he⟩ := (axes d A w hJ hp hi hc hk).first_control
    (casimir_polynomial d A w a) (fun l ↦ word d A w l.reverse) (word_run d A w) k
  refine ⟨s,C,hC,?_,he⟩
  intro R hR
  obtain ⟨l,rfl⟩ := hs R hR
  exact ⟨l.reverse,rfl⟩

theorem axis_control (i : CompactIndex S.space ⊕ SplitIndex S.space) :
    ByWord d A w p (fun x ↦ p (derived d w (A.axis i) x)) := by
  cases i with
  | inl i => exact word_small d A w p [i]
  | inr k => exact split_control d A w hJ hp hi hc hk a k

theorem derived_control (X : real S.space) :
    ByWord d A w p (fun x ↦ p (derived d w X x)) := by
  have hd := Dominated.sum Finset.univ
    (fun i x ↦ ‖tracePair S.sig (A.dualAxis i) X‖ * p (derived d w (A.axis i) x))
    (fun i _ ↦ Dominated.scale (axis_control d A w hJ hp hi hc hk a i) (norm_nonneg _))
  refine hd.mono fun x ↦ ?_
  have e := congrArg (fun Y ↦ derived d w Y x) (A.forward X)
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply] at e
  rw [← e]
  grw [Finset.map_sum_le_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Complex.coe_smul,map_smul_eq_mul,Complex.norm_real]

theorem infinitesimal_control (X : tangentSpace S) :
    ByWord d A w p (fun x ↦ p (WeakAction.operator d w X x)) := by
  obtain ⟨_,Y,hY,rfl⟩ := X
  exact derived_control d A w hJ hp hi hc hk a ⟨Y,hY⟩

end BMSZ.Howe.Moderate
