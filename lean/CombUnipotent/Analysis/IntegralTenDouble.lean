import CombUnipotent.Analysis.IntegralTenDiagram

/-! # General corrected Proposition 7.4 on the actual classical groups -/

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

/-- Fubini, both iterated quotient maps and the natural equivariant
isomorphism in (7.7), with the actual polynomial geometry. -/
def Conclusion (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ : ℝ) : Prop :=
  ∃ (X : Product l m ≃L[ℂ] Model n) (hX : Splits X d.ambient d.first d.second d.j d.ι),
    Corrected (S := S.sig) (T := A.sig) (U := U.sig) (R := R.sig) X
      S.native.geometry A.native.geometry R.native.geometry hX S.dg A.dg π J μ
        S.native.profile A.native.profile R.native.profile

theorem proposition_7_4 (h : d.Phases)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (h₁ : 0 < ActualMargins.first S.sig A.sig μ) (h₂ : 0 < ActualMargins.second S.sig A.sig U.sig)
    (h₃ : S.sig.kind.delta < ActualMargins.first S.sig A.sig μ + ActualMargins.second S.sig A.sig U.sig) :
    d.Conclusion π J μ := by
  have := A.right
  have := S.right
  have := A.σfinite
  have := S.σfinite
  exact (d.normalization h).proposition_7_4 S.native.geometry A.native.geometry
    R.native.geometry ⟨d.src,d.tgt,h₁,h₂,h₃⟩ hπ (pairing hb) hb

theorem split {κ : ℕ} (h : d.Phases) (hs : Split S.sig A.sig U.sig κ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(κ:ℝ) - 1 < μ) (χ : UnitaryCharacter A.G) :
    d.Conclusion (χ.twist π) J μ := by
  have e := Margins.of_split hs hμ
  exact d.proposition_7_4 h (χ.strong π hπ) ((χ.bounded π J).mpr hb)
    e.initial e.middle e.joint

end Diagram

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
