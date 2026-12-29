import CombUnipotent.Howe.ModeratePolarization
import CombUnipotent.Analysis.NativeRallisSourceDiagonal
import CombUnipotent.Howe.CompactJetGenerators

/-!
# Infinitesimal estimates for the native Cartan splitting

A local growth bound along the real directions and compact
invariance suffice. The compact lines act isometrically and the
other lines have a bounded defect in the same norm.
-/

noncomputable section
namespace BMSZ.Howe.Moderate
open Analysis Analysis.Polar.Lie Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.Positive Analysis.QuotientDual Analysis.OpenCell Analysis.OpenCell.Compact
open Theory.GoodIntegral.Generation Theory.GoodOscillator
open Sobolev Filter Topology
open scoped Classical InnerProductSpace ComplexConjugate
open Theta RallisRange

variable {S : ClassicalGroup} (d : S.CoverData) (A : CartanAxes S.space S.sig)
  {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  {π : S.G →* (E →L[ℂ] E)} (w : WeakAction (S := S) π)
variable {p : Seminorm ℂ E} {J : Form E}
  (hJ : ∀ x, J x x = ↑((p x)^2)) (hp : Continuous p)
  (hi : ∀ x, p x = 0 → x = 0) (hc : RallisRange.SourceNorms.LocalGrowth d π p)
  (hk : ∀ (k : S.native.K) x, p (π k.val x) = p x)

variable [PolynormableSpace ℂ E] [SeparatingDual ℂ E]

include hJ hp hi hc in
theorem operator_defect (X : real S.space) :
    ∃ C : ℝ, 0 ≤ C ∧ Defect p J (derived d w X) C := by
  obtain ⟨C,hC,h⟩ := SourceNorms.diagonal_bound d w hJ hp hc X
  exact ⟨6*C,by positivity,defect_bound hJ hC h hi⟩

include hJ hp hi hk in
theorem compact_skew (i : CompactIndex S.space) : Skew J (derived d w (A.a i)) := by
  have e (x : E) : |(J x (derived d w (A.a i) x)).re| ≤ 0 * (p x)^2 := by
    let L : E →L[ℂ] ℂ := ⟨J x,SourceNorms.form_continuous hJ hp x⟩
    apply SourceNorms.derivative_estimate (compact_derivative d A w i x L)
    filter_upwards with t
    change (J x (π (compactLine d A i t).val x)).re ≤
      (J x (π (compactLine d A i 0).val x)).re + _
    rw [(line_direction d A i).zero,Subgroup.coe_one,map_one,one_apply_eq_self,hJ,
      Complex.ofReal_re,zero_mul,zero_mul,add_zero]
    exact (Complex.re_le_norm _).trans
      ((SourceNorms.HasForm.bounded hJ _ _).trans_eq (by rw [hk,sq]))
  intro x y
  have hh := defect_bound hJ le_rfl e hi x y
  rw [mul_zero,zero_mul,zero_mul] at hh
  exact eq_neg_of_add_eq_zero_left (abs_nonpos_iff.mp hh)

theorem casimir_commutes (X : tangentSpace S) :
    Commute (casimir d A w) (WeakAction.operator d w X).toLinearMap := by
  let T : E →L[ℂ] E := ⟨casimir d A w,casimir_continuous d A w⟩
  have he (g) (x) : T (π g x) = π g (T x) :=
    DFunLike.congr_fun (casimir_central d A w g).eq x
  unfold Commute SemiconjBy
  ext x
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have h := WeakAction.operator_test d w X x (L.comp T)
  simp only [ContinuousLinearMap.comp_apply,he] at h
  exact h.unique (WeakAction.operator_test d w X (T x) L)

include hJ hp hi hc hk in
theorem axes : Axes p J (fun i ↦ derived d w (A.a i)) (fun k ↦ derived d w (A.p k))
    (casimir d A w) :=
  ⟨hJ,compact_skew d A w hJ hp hi hk,
    fun k ↦ operator_defect d w hJ hp hi hc (A.p k),
    casimir_apply d A w,fun i ↦ casimir_commutes d A w (toTangent S (A.a i))⟩

end BMSZ.Howe.Moderate
