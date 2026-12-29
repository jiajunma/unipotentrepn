import CombUnipotent.Analysis.ConvergentLift
import CombUnipotent.Analysis.NativeOscillator

/-!
# JAMS (6.7)–(6.9) for the normalized oscillator

Fix the source and target and their oscillator, independently of the source
representation, its growth exponent and the normalization of Haar measure.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair

open MeasureTheory QuotientDual RootDensity Symplectic Heisenberg
open Symplectic.Two ActualMargins

variable {S A : ClassicalGroup} (P : SchrödingerPair S A)
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  (dg : Measure A.G) [dg.IsHaarMeasure] (hπ : ∀ x, Continuous fun g ↦ π g x)
  (h : Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim)
    S.sig.dim A.native.profile π J)

include hπ h

/-- The same completed integral works for both 6.11 and the corrected
growth estimate of 6.12. The loss uses the actual margin of the witness. -/
theorem integral :
    ∃ μ, 0 < first S.sig A.sig μ ∧
      Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J ∧
      ∃ p q c, ∃ I : MatrixIntegral dg (coefficients π J) (fun g ↦ P.ω.coeff (1,g)) p q c,
        0 < c ∧ Projects P.ω I π ∧
        QuotientDual.Paired ((Symplectic.target P.ω).onQuotient I)
          ((Symplectic.target P.ω).onRight I) (Pairing.reduce I.form) ∧
        Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
          ((Symplectic.target P.ω).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨μ, hμ, hb⟩ := h
  have hD : 0 < first S.sig A.sig μ := by unfold first; linarith
  have := A.native.inv dg
  have : dg.IsMulRightInvariant := by
    rw [← Measure.inv_eq_self dg]
    infer_instance
  exact ⟨μ, hD, hb, P.model.quotient P.dual (A.native.haar dg) S.native.hc A.native.hc
    hD S.native.geometry hπ (pairing hb) hb⟩

/-- Absolute convergence, joint continuity and multilinearity in the four
original variables, with the unique continuous extension to completed tensors. -/
theorem lemma_6_11 :
    (∀ x y u v, Integrable (fun g ↦ J (π g x) u * P.ω.coeff (1,g) y v) dg) ∧
    Continuous (fun z : (E × Model P.dim) × V × Model P.dim ↦
      ∫ g, J (π g z.1.1) z.2.1 * P.ω.coeff (1,g) z.1.2 z.2.2 ∂dg) ∧
    ∃! D : Pairing (CompletedTensor E (Model P.dim)) (CompletedTensor V (Model P.dim)),
      Continuous (fun z : CompletedTensor E (Model P.dim) × CompletedTensor V (Model P.dim) ↦
        D z.1 z.2) ∧
      ∀ x y u v, fourLinear D x y u v = ∫ g, J (π g x) u * P.ω.coeff (1,g) y v ∂dg := by
  obtain ⟨_, _, _, _, _, _, I, _⟩ := P.integral dg hπ h
  exact ⟨I.integrable, I.continuous_four, I.form, ⟨I.continuous_form, I.fourLinear_formula⟩,
    fun D hD ↦ I.unique D hD.1 hD.2⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.SchrödingerPair
