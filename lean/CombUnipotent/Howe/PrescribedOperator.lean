import CombUnipotent.Howe.PrescribedShift

/-!
# The continuous elliptic operator on the compact restriction

Invariance of the compact tensor under the group implies
commutation with each compact infinitesimal generator.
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

def elliptic : Module.End ℂ E := shift fun i ↦ (Sobolev.generator d A w i).toLinearMap

theorem elliptic_apply (x : E) :
    elliptic d A w x = x - ∑ i, Sobolev.generator d A w i (Sobolev.generator d A w i x) :=
  shift_apply _ _

theorem elliptic_continuous : Continuous (elliptic d A w) := by
  simp_rw [show ⇑(elliptic d A w) =
    fun x ↦ x - ∑ i, Sobolev.generator d A w i (Sobolev.generator d A w i x) from
    funext (elliptic_apply d A w)]
  exact continuous_id.sub (continuous_finsetSum _ fun i _ ↦
    (Sobolev.generator d A w i).continuous.comp (Sobolev.generator d A w i).continuous)

theorem power_continuous (n : ℕ) : Continuous ⇑(elliptic d A w ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact continuous_id
  | succ n ih =>
    rw [pow_succ']
    exact (elliptic_continuous d A w).comp ih

variable [PolynormableSpace ℂ E] [SeparatingDual ℂ E]

theorem elliptic_commutes (i : CompactIndex S.space) :
    Commute (elliptic d A w) (derived d w (A.a i)) := by
  let T : E →L[ℂ] E := ⟨elliptic d A w,elliptic_continuous d A w⟩
  have he (k : S.native.K) (x : E) : T (π k.val x) = π k.val (T x) :=
    DFunLike.congr_fun ((Commute.one_left _).add_left (derived_laplace d A w k)).eq x
  unfold Commute SemiconjBy
  ext x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have h := compact_derivative d A w i x (L.comp T)
  simp only [ContinuousLinearMap.comp_apply,he] at h
  exact h.unique (compact_derivative d A w i (T x) L)

end BMSZ.Howe.Prescribed
