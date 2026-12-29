import CombUnipotent.Analysis.NativeGramBound
import CombUnipotent.Analysis.NativeGramSeparation

/-! # The positive exponent range, including equality of the two dimensions in the threshold -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory BMSZ.Analysis.Positive QuotientDual
attribute [local instance] dk_compact dk_count

variable (A : ClassicalGroup)

theorem decay_le_spherical {N : ℝ} (hN : A.sig.kind.nu A.sig.dim ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ g, A.decay N g ≤ C * A.native.spherical g := by
  obtain ⟨C,hC,hb⟩ := A.decay_lower
  refine ⟨C,hC,fun g ↦ le_trans ?_ (hb g)⟩
  unfold decay
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonpos_left hN (neg_nonpos.mpr (half_pos (Data.mult_pos _)).le))
    (mass_nonneg _))

variable (dg : Measure A.G) [dg.IsHaarMeasure]

theorem damped_convolution {N η : ℝ} (hN : A.sig.kind.nu A.sig.dim ≤ N) (he : 0 < η) :
    Integrable (fun z : A.G × A.G ↦ A.damped η z.1 * A.damped η (z.1*z.2) *
      A.decay N z.2) (dg.prod dg) := by
  have := A.native.localG
  obtain ⟨C,hC,hb⟩ := A.decay_le_spherical hN
  have hi := A.native.formula.convolution (A.damped_cont η) (fun g ↦ (A.damped_pos _ g).le)
    (fun k g ↦ by simpa using A.damped_compact η k 1 g) (A.damped_spherical dg he)
  have h := A.damped_cont η
  refine (hi.const_mul C).mono'
    (((h.comp continuous_fst).mul (h.comp continuous_mul)).mul
      ((A.decay_cont N).comp continuous_snd)).aestronglyMeasurable ?_
  filter_upwards with z
  have hp := mul_nonneg (A.damped_pos η z.1).le (A.damped_pos η (z.1*z.2)).le
  rw [Real.norm_of_nonneg (mul_nonneg hp (A.decay_pos _ _).le), mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hb _) hp

variable {A} {d : A.CoverData} {E V : Type}
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}

/-- In the square-integrable range there is no need to keep the initial
invariant form. Right translation gives the invariant form we need. -/
theorem Contragredient.positive_diagonal (b : Contragredient d π σ J)
    {N μ : ℝ} (hN : A.sig.kind.nu A.sig.dim ≤ N) (hμ : 0 < μ)
    (h : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J) :
    ∃ F, UnitaryForm (fun g ↦ π g) F ∧ DiagonalBound dg (A.decay N) π J F := by
  have := A.native.localG
  have := A.native.inv dg
  have : dg.IsMulRightInvariant := by rw [← Measure.inv_eq_self dg]; infer_instance
  obtain ⟨s,hs⟩ := b.coefficient_tests
  obtain ⟨η,hη,he⟩ := exists_between hμ
  obtain ⟨D,p,q,_,hp,_,hb⟩ := A.spend h he
  have hc (v) : Continuous fun x ↦ J x v :=
    b.pairing.continuous.comp (continuous_id.prodMk continuous_const)
  exact CoefficientGram.exists_unitary (dg := dg) (π := π) (J := J) (s := s)
    (Z := A.decay N) (f := A.damped η) b.left.strong hc hs
    (A.decay_cont N) (fun g ↦ (A.decay_pos N g).le) (fun g ↦ (A.damped_pos η g).le)
    (A.damped_square dg hη) (A.damped_convolution dg hN hη) hp hb

theorem Contragredient.unitary_diagonal (b : Contragredient d π σ J)
    (S : ClassicalGroup) (hs : A.sig.kind.nu A.sig.dim + A.sig.kind.extra ≤ S.sig.dim)
    (hu : ∃ F, UnitaryForm (fun g ↦ π g) F) (ho : Overconvergent S A π J) :
    ∃ F, UnitaryForm (fun g ↦ π g) F ∧
      DiagonalBound dg (A.decay S.sig.dim) π J F := by
  obtain ⟨μ,hm,h⟩ := ho.ordinary
  rcases le_or_gt μ 0 with hμ|hμ
  · obtain ⟨F,hF⟩ := hu
    exact ⟨F,hF,A.nonpositive_diagonal dg hF b.left.strong hμ hm h⟩
  have he : 0 ≤ A.sig.kind.extra := by cases A.sig.kind <;> norm_num [Kind.extra]
  exact b.positive_diagonal dg (by linarith) hμ h

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
