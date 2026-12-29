import CombUnipotent.Analysis.NativeDouble
import CombUnipotent.Analysis.IntegralTenPositive

/-!
# Ordinary and overconvergent tests on the diagrams in JAMS 7.11

The weaker quaternionic hypothesis at size k is sufficient for the first lift.
The assertion about k−2 uses the ordinary second-lift hypothesis at k.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open MeasureTheory RootDensity Symplectic Heisenberg QuotientDual
open Symplectic.Two ActualMargins BMSZ.Theory.GoodIntegral
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {P : SchrödingerPair S A} {B : Block.System A U R}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ E] {μ : ℝ} {k κ : ℕ}
  {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V} (F : Doubling P B)
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)

namespace Doubling
include hπ hb

/-- The first assertion is retained even when the second test fails.
In both implications the exponent is the one furnished by this first lift. -/
theorem lemma_7_11_first (h : Split S.sig A.sig U.sig κ)
    (hμ : -(κ : ℝ) - (if S.sig.kind = .Cstar then 3 else 1) < μ)
    (χ : UnitaryCharacter A.G) :
    Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim) S.sig.dim
      A.native.profile (χ.twist π) J ∧
    ∃ p q c, ∃ I : MatrixIntegral A.dg (coefficients (χ.twist π) J)
        (fun g ↦ F.d.first.coeff (1,g)) p q c,
      0 < c ∧ Projects F.d.first I (χ.twist π) ∧
      Bounded S.native.geometry S.sig.kind.mult (Symplectic.corrected S.sig A.sig μ)
        S.native.profile ((Symplectic.target F.d.first).onQuotient I) (Pairing.reduce I.form) ∧
      (-(κ:ℝ) - 1 < μ → Convergent S.native.geometry S.sig.kind.mult
        (S.sig.kind.nu S.sig.dim) U.sig.dim S.native.profile
        ((Symplectic.target F.d.first).onQuotient I) (Pairing.reduce I.form)) ∧
      (strictExtra S.sig.kind κ < μ → Convergent S.native.geometry S.sig.kind.mult
        (S.sig.kind.nu S.sig.dim + S.sig.kind.extra) U.sig.dim S.native.profile
        ((Symplectic.target F.d.first).onQuotient I) (Pairing.reduce I.form)) :=
  ClassicalGroup.lemma_7_11 F.d.D hπ hb h hμ χ

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]

/-- All unitary twists, using a fixed diagram, for every term in Lemma 7.9. -/
theorem lemma_7_11 (ha : Appears S.sig A.sig U.sig k κ) (hμ : -(κ : ℝ) - 1 < μ) :
    F.d.BothOrders F.standard π J μ 0 ∧
    (S.sig.dim + 2 = k ∨ strictExtra S.sig.kind κ < μ →
      F.d.BothOrders F.standard π J μ S.sig.kind.extra) := by
  obtain ⟨h,h'⟩ := F.d.estimates_of_summand (OscillatorChoice.phases F.standard) hπ ha hb hμ
  have he := (ha.margins hμ).1.middle
  exact ⟨F.d.both_orders F.standard he h, fun t ↦ F.d.both_orders F.standard he (h' t)⟩

/-- The smaller C* term uses the same two outer spaces. This assertion about
integrals does not replace the full coinvariants in Lemma 7.9(d). -/
theorem smaller {s : Signature} (h : Split s A.sig U.sig κ) (hs : s.kind = .Cstar)
    (ht : S.sig.kind = .Cstar) (hd : S.sig.dim + 2 = s.dim) (hμ : -(κ : ℝ) - 1 < μ) :
    ActualMargins.first S.sig A.sig μ = ActualMargins.first s A.sig μ - 2 ∧
    ActualMargins.second S.sig A.sig U.sig = 6 ∧
    F.d.BothOrders F.standard π J μ 0 ∧ F.d.BothOrders F.standard π J μ S.sig.kind.extra := by
  obtain ⟨hd',he,_⟩ := h.smaller hs S.sig ht hd hμ
  have ha : Appears S.sig A.sig U.sig s.dim κ := Or.inr ⟨s,h,hs,ht,hd,rfl⟩
  obtain ⟨ho,hx⟩ := F.lemma_7_11 hπ hb ha hμ
  exact ⟨hd',he,ho,hx (Or.inl hd)⟩

end Doubling

/-- There is no group or phase parameter left to supply for any summand.
The two block maps stay fixed as the middle signature varies. -/
theorem Block.System.all_summands [PolynormableSpace ℂ E] [FirstCountableTopology E]
    (B : Block.System A U R) (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(κ : ℝ) - 1 < μ) (s : Signature) (ha : Appears s A.sig U.sig k κ) :
    ∃ (P : SchrödingerPair (standardGroup s) A) (F : Doubling P B),
      F.d.BothOrders F.standard π J μ 0 ∧
      (s.dim + 2 = k ∨ strictExtra s.kind κ < μ →
        F.d.BothOrders F.standard π J μ s.kind.extra) := by
  have ht : Appears (standardGroup s).sig A.sig U.sig k κ := by simpa using ha
  have hm := (ht.margins hμ).1
  obtain ⟨P⟩ := schrodinger_exists (standardGroup_cover s) B.source hm.start
  let F := P.doubling B hm.stop
  obtain ⟨ho,hx⟩ := F.lemma_7_11 hπ hb ht hμ
  refine ⟨P,F,ho,?_⟩
  simpa only [standardGroup_sig] using hx

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
