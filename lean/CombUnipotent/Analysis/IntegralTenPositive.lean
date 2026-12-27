import CombUnipotent.Analysis.IntegralTenSingle
import CombUnipotent.Analysis.PositiveSingle

/-! # The positive integral with its corrected order for arbitrary admissible exponents -/

noncomputable section
namespace BMSZ.Analysis.SectionTen
open BMSZ.Orbit BMSZ.Orbit.SYD BMSZ.Orbit.MYD _root_.ILS _root_.ACResult
open scoped Classical

open StarExact StarExact.IntegralTests Moment MeasureTheory QuotientDual Topology

universe u
namespace InductionStep
open BMSZ.Analysis.Positive
open scoped ComplexConjugate

open RootDensity Symplectic Heisenberg Positive.ClassicalRoots
open RadialPolynomial
open Symplectic.Two ActualMargins
namespace ClassicalGroup

variable {S A U R : ClassicalGroup} {l m n : ℕ}
  {B : Oscillator (S.G × A.G) l} {C : Oscillator (U.G × S.G) m}
  {O : Oscillator (R.G × S.G) n} {j : A.G →* R.G} {ι : U.G →* R.G}
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}
variable {p : Seminorm ℂ (CompletedTensor E (Model l))}
  {q : Seminorm ℂ (CompletedTensor V (Model l))} {c : ℝ}
  (D : DualPair S.native.defining A.native.defining B)
  (hd : A.sig.kind = S.sig.kind.dual)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)

include D hd hπ hb

theorem theorem_6_15 {f : E →L⋆[ℂ] V} (hf : DenseRange f)
    (hF : UnitaryForm (fun g ↦ π g) (realize J f))
    (h : A.sig.kind.nu A.sig.dim ≤ S.sig.dim)
    (hμ : A.sig.kind.nu A.sig.dim + A.sig.kind.extra - S.sig.dim < μ) :
    ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients π J) (fun g ↦ B.coeff (1,g)) p q c,
      0 < c ∧ OscillatorLift B π f I ∧ Projects B I π ∧
      QuotientDual.Paired ((Symplectic.target B).onQuotient I)
        ((Symplectic.target B).onRight I) (Pairing.reduce I.form) ∧
      Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
        ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) := by
  have he : 0 ≤ A.sig.kind.extra := by cases A.sig.kind <;> norm_num [Kind.extra]
  have hm : 0 < first S.sig A.sig μ := by unfold ActualMargins.first; linarith
  obtain ⟨p,q,c,I,hc,hl⟩ := A.native.single_6_15 A.dg hF hπ hf hb D
    S.native.matched.signature hd h hμ
  exact ⟨p,q,c,I,hc,hl,specified D hd hπ hb hm I⟩

omit hd in
theorem lemma_7_11 [ContinuousSMul ℂ E] {κ : ℕ} {U : Signature}
    (h : Split S.sig A.sig U κ)
    (hμ : -(κ:ℝ) - (if S.sig.kind = .Cstar then 3 else 1) < μ) (χ : UnitaryCharacter A.G) :
    Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim) S.sig.dim
      A.native.profile (χ.twist π) J ∧
    ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients (χ.twist π) J) (fun g ↦ B.coeff (1,g)) p q c,
      0 < c ∧ Projects B I (χ.twist π) ∧
      Bounded S.native.geometry S.sig.kind.mult (corrected S.sig A.sig μ) S.native.profile
        ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form) ∧
      (-(κ:ℝ) - 1 < μ → Convergent S.native.geometry S.sig.kind.mult
        (S.sig.kind.nu S.sig.dim) U.dim S.native.profile
        ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form)) ∧
      (strictExtra S.sig.kind κ < μ → Convergent S.native.geometry S.sig.kind.mult
        (S.sig.kind.nu S.sig.dim + S.sig.kind.extra) U.dim S.native.profile
        ((Symplectic.target B).onQuotient I) (Pairing.reduce I.form)) := by
  have := A.right
  exact D.lemma_7_11 h (A.native.haar A.dg) S.native.hc A.native.hc hμ
    S.native.geometry hπ (pairing hb) hb χ

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
