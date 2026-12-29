import CombUnipotent.Howe.CompactRank
import CombUnipotent.Analysis.NativeLift

/-!
# Formula (6.8) with arbitrary Haar normalization for compact sources

Use the compact seminorm estimates directly, with the total Haar
mass as constant. The original exponent of Proposition 6.12 is valid
because we can choose a convergence margin exceeding the loss threshold.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory Symplectic Heisenberg QuotientDual StarExact.Decay
open scoped Classical ComplexConjugate
open BMSZ.Howe.CompactSource
attribute [local instance] Two.model_poly CompletedTensor.polynormable CompletedTensor.first_countable
  QuotientDual.polynormable_quotient StarExact.full_t2 StarExact.full_smul

namespace SchrödingerPair
variable {S A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}
variable (P : SchrödingerPair S A)

open Symplectic.Two ActualMargins
variable [CompactSpace A.G]
  {V : Type} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {dg : Measure A.G} [dg.IsHaarMeasure]
  {p : Seminorm ℂ (CompletedTensor E (Model P.dim))}
  {q : Seminorm ℂ (CompletedTensor V (Model P.dim))} {c : ℝ}
  (I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c)
  (a : Contragredient P.source π σ J)
include a

theorem compact_integral (m : Measure A.G) [m.IsHaarMeasure] :
    ∃ r s, Nonempty (MatrixIntegral m (coefficients π J)
      (fun g ↦ P.ω.coeff (1,g)) r s (m.real Set.univ)) := by
  obtain ⟨p₁,p₂,hp₁,hp₂,hπ⟩ := a.compact_tests
  obtain ⟨q₁,q₂,hq₁,hq₂,hω⟩ := P.oscillator_tests
  have hm (x w v u) : AEStronglyMeasurable
      (fun g ↦ coefficients π J g x v * P.ω.coeff (1,g) w u) m :=
    ((a.pairing.continuous.comp ((a.left.strong x).prodMk continuous_const)).mul
      ((P.ω.coeff_continuous w u).comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  have h := matrix_integral_of_integrable hp₁ hq₁ hp₂ hq₂ hπ hω
    (fun _ ↦ mul_nonneg zero_le_one zero_le_one) hm (integrable_const _)
  simp only [integral_const,smul_eq_mul,mul_one] at h
  exact ⟨_,_,h⟩

theorem compact_decay :
    Bounded S.native.geometry S.sig.kind.mult ((A.sig.dim : ℝ) - S.sig.kind.nu S.sig.dim)
      S.native.profile ((Symplectic.target P.ω).onQuotient I) (Pairing.reduce I.form) := by
  let η := A.sig.kind.nu A.sig.dim - S.sig.dim + |S.sig.kind.delta| + 1
  have hm : 0 < first S.sig A.sig η := by
    unfold first η
    linarith [abs_nonneg S.sig.kind.delta]
  have ht : S.sig.kind.delta ≤ first S.sig A.sig η := by
    unfold first η
    linarith [le_abs_self S.sig.kind.delta]
  have hb := (P.proposition_6_12 I a hm (a.compact_bound η)).2.2.2
  rwa [corrected,loss_zero ht,sub_zero] at hb

theorem compact_lift (m : Measure A.G) [m.IsHaarMeasure] :
    ∃ r s, ∃ L : MatrixIntegral m (coefficients π J)
      (fun g ↦ P.ω.coeff (1,g)) r s (m.real Set.univ),
      L.form.ker = differences P.ω π ∧
      Contragredient P.target ((Symplectic.target P.ω).onQuotient L)
        ((Symplectic.target P.ω).onRight L) (Pairing.reduce L.form) ∧
      Bounded S.native.geometry S.sig.kind.mult ((A.sig.dim : ℝ) - S.sig.kind.nu S.sig.dim)
        S.native.profile ((Symplectic.target P.ω).onQuotient L) (Pairing.reduce L.form) := by
  obtain ⟨r,s,⟨L⟩⟩ := P.compact_integral a m
  exact ⟨r,s,L,compact_kernel L a,(P.dual_of_length L a P.thetaLength).2,P.compact_decay L a⟩

end SchrödingerPair
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
