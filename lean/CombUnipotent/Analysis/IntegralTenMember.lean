import CombUnipotent.Analysis.IntegralTenRange
import CombUnipotent.Analysis.SymplecticTested
import CombUnipotent.Analysis.PositivePeterNative

/-! # The canonical compact measure and a member of the comparison family -/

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


abbrev dk (R : ClassicalGroup) : Measure R.native.K := by
  have : CompactSpace R.native.K := R.native.compact
  have : SecondCountableTopology R.native.K :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact (Measure.haar (G := R.native.K)).inv

theorem nonzero (S : ClassicalGroup) : S.dg ≠ 0 := by
  intro h
  have hs := (isOpen_univ : IsOpen (Set.univ : Set S.G)).measure_pos S.dg Set.univ_nonempty
  simp [h] at hs

variable {A S U R : ClassicalGroup} {l m n : ℕ}
namespace Diagram
variable (d : Diagram S A U R l m n)
open Heisenberg.TensorIdentification
attribute [local instance] model_poly CompletedTensor.polynormable
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
attribute [local instance] polynormable_quotient CompletedTensor.first_countable first_quotient

variable [ContinuousSMul ℂ E] {κ : ℕ} {a b : Three} {P Q : MarkedCycle} {W : WeakAC.{0} U.G}
  (χ : UnitaryCharacter R.G) (γ : UnitaryCharacter A.G)

/-- The two geometric comparisons concern the actual integral quotients. -/
def Comparisons (W : WeakAC.{0} U.G) (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V)
    (μ : ℝ) (a b : Three) (P Q : MarkedCycle) : Prop :=
  ∀ Z : Two.Averages S.dg A.dg (γ.twist π) J d.first d.second S.sig A.sig U.sig
      S.native.coord A.native.coord μ A.native.profile,
    Convergent A.native.geometry A.sig.kind.mult (A.sig.kind.nu A.sig.dim) S.sig.dim
      A.native.profile (γ.twist π) J →
    Convergent S.native.geometry S.sig.kind.mult (S.sig.kind.nu S.sig.dim) U.sig.dim
      S.native.profile ((Symplectic.target d.first).onQuotient (Z.I.source.step 1))
      (Pairing.reduce (Z.I.source.form 1)) →
    Symplectic.Geometry d.first (Z.I.source.step 1) (γ.twist π) a P ∧
    Symplectic.Geometry d.second Z.I.left
      ((Symplectic.target d.first).onQuotient (Z.I.source.step 1)) b Q ∧
    W.has (weighted (χ.val.comp d.ι) ((Symplectic.target d.second).onQuotient Z.I.left))
      (forget b.integral)

theorem member (h : d.Phases) (hs : Split S.sig A.sig U.sig κ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(κ:ℝ) - 1 < μ) (he : ∀ g, γ.val g = χ.val (d.j g))
    (hi : Positive.Irreducible (trivialFull d.ambient)) (hι : Continuous d.ι)
    (geo : d.Comparisons χ γ W π J μ a b P Q) :
    ∃ T : Tested A.dg R.dk R.native.K.subtype d.j d.ι W (coefficients π J)
        (weighted χ.val (trivialAction d.ambient)) a b P Q,
      Moderate (RadialGrowth.weight U.native.coord) T.out := by
  have := A.right
  have := S.right
  have := A.σfinite
  have := S.σfinite
  have : CompactSpace R.native.K := R.native.compact
  have : SecondCountableTopology R.native.K :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨T,ht⟩ := (d.normalization h).tested_growth (dk := R.dk) (i := R.native.K.subtype)
    S.native.geometry A.native.geometry R.native.geometry hs hμ hπ (pairing hb) hb
    χ.val χ.cont γ he S.nonzero hi continuous_subtypeVal hι geo
  exact ⟨T,ht fun y ↦ χ.unit _⟩

end Diagram

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
