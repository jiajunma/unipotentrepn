import CombUnipotent.Analysis.IntegralTenSingle

/-!
# JAMS (6.7) from the convergence condition on the representation

The same integral supplies absolute convergence, the continuous four-variable
pairing, and the projection and corrected bound on the completed quotient.
No choice of input exponent is part of the data of the lift.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup

open MeasureTheory QuotientDual RootDensity Symplectic Heisenberg
open Symplectic.Two ActualMargins

variable {S A : ClassicalGroup} {l : ℕ} {B : Oscillator (S.G × A.G) l}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
  (D : DualPair S.native.defining A.native.defining B)
  (hd : A.sig.kind = S.sig.kind.dual) (hπ : ∀ x, Continuous fun g ↦ π g x)
  (h : Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim)
    S.sig.dim A.native.profile π J)

include D hd hπ h

/-- Definitions 6.5 and 6.9, with no prescribed exponent or choice of
matrix integral, imply the quotient and growth assertions of 6.12. -/
theorem lift_of_convergent :
    ∃ μ, 0 < first S.sig A.sig μ ∧
      Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J ∧
      ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients π J) (fun g ↦ B.coeff (1,g)) p q c,
        0 < c ∧ Projects B I π ∧
        QuotientDual.Paired ((Symplectic.target B).onQuotient I)
          ((Symplectic.target B).onRight I) (Pairing.reduce I.form) ∧
        Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
          ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) := by
  obtain ⟨μ, hμ, hb⟩ := h
  have hD : 0 < first S.sig A.sig μ := by unfold first; linarith
  exact ⟨μ, hD, hb, proposition_6_12 D hd hπ hb hD⟩

/-- Lemma 6.11 on all four original variables. The continuous bilinear
extension of this pairing to completed tensors is the form above. -/
theorem lemma_6_11_convergent :
    (∀ (x : E) (y : Model l) (u : V) (v : Model l),
      Integrable (fun g ↦ J (π g x) u * B.coeff (1,g) y v) A.dg) ∧
    Continuous (fun z : (E × Model l) × V × Model l ↦
      ∫ g, J (π g z.1.1) z.2.1 * B.coeff (1,g) z.1.2 z.2.2 ∂A.dg) := by
  obtain ⟨_, _, _, _, _, _, I, _⟩ := lift_of_convergent D hd hπ h
  exact ⟨I.integrable, I.continuous_four⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
