import CombUnipotent.Analysis.IntegralTenDouble

/-! # The range of Proposition 7.4 in the signature variables of the paper -/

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

variable {A S U R : ClassicalGroup} {l m n : ℕ}
namespace Diagram
variable (d : Diagram S A U R l m n)
open Heisenberg.TensorIdentification
attribute [local instance] model_poly CompletedTensor.polynormable
variable {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]

theorem corrected (h : d.Phases) (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (h₁ : 0 < ActualMargins.first S.sig A.sig μ) (h₂ : 0 < ActualMargins.second S.sig A.sig U.sig)
    (h₃ : (S.sig.kind = .Cstar ∨ S.sig.kind = .Dstar) →
      ActualMargins.second S.sig A.sig U.sig = 2 → 2 < ActualMargins.first S.sig A.sig μ) :
    d.Conclusion π J μ :=
  d.proposition_7_4 h hπ hb h₁ h₂ ((Margins.iff d.src d.tgt h₁ h₂).mpr h₃).joint

theorem ordinary (h : d.Phases) (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (h₁ : 0 < ActualMargins.first S.sig A.sig μ) (h₂ : 0 < ActualMargins.second S.sig A.sig U.sig)
    (h₃ : S.sig.kind ≠ .Cstar) (h₄ : S.sig.kind ≠ .Dstar) :
    d.Conclusion π J μ :=
  d.corrected h hπ hb h₁ h₂ fun hs ↦ (hs.elim h₃ h₄).elim

variable {κ : ℕ}

include d in
theorem split_input (h : 2 ≤ S.sig.dim)
    (hl : R.sig.p = ActualMargins.half S.sig) (hr : R.sig.q = ActualMargins.half S.sig)
    (hκ : U.sig.p = A.sig.p + κ) : Split S.sig A.sig U.sig κ := by
  have hp := d.signature.left
  have hq := d.signature.right
  exact ⟨h,d.src,d.tgt,hκ,by omega,by unfold Signature.dim; omega⟩

theorem split_ambient (h : d.Phases) (hs : 2 ≤ S.sig.dim)
    (hl : R.sig.p = ActualMargins.half S.sig) (hr : R.sig.q = ActualMargins.half S.sig)
    (hκ : U.sig.p = A.sig.p + κ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(κ:ℝ) - 1 < μ) (χ : UnitaryCharacter A.G) :
    d.Conclusion (χ.twist π) J μ :=
  d.split h (d.split_input hs hl hr hκ) hπ hb hμ χ

include d in
theorem smaller {S₂ : ClassicalGroup} {i j k : ℕ} (d₂ : Diagram S₂ A U R i j k) (h : d₂.Phases)
    (hs : 2 ≤ S.sig.dim) (hl : R.sig.p = ActualMargins.half S.sig) (hr : R.sig.q = ActualMargins.half S.sig)
    (hκ : U.sig.p = A.sig.p + κ)
    (hc : S.sig.kind = .Cstar) (hc₂ : S₂.sig.kind = .Cstar) (hd : S₂.sig.dim + 2 = S.sig.dim)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(κ:ℝ) - 1 < μ) (χ : UnitaryCharacter A.G) :
    d₂.Conclusion (χ.twist π) J μ ∧
    S₂.sig.kind.nu S₂.sig.dim + S₂.sig.kind.extra - U.sig.dim <
      Symplectic.corrected S₂.sig A.sig μ := by
  obtain ⟨e,h'⟩ := Margins.smaller (d.split_input hs hl hr hκ) hμ hc hc₂ hd
  exact ⟨d₂.proposition_7_4 h (χ.strong π hπ) ((χ.bounded π J).mpr hb)
    e.initial e.middle e.joint,h'⟩

end Diagram

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
