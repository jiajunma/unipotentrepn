import CombUnipotent.Analysis.IntegralTenReading

/-! # Two upper bounds produce both triples of cycles -/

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
variable {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] {μ : ℝ} {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V}

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
attribute [local instance] polynormable_quotient CompletedTensor.first_countable first_quotient

variable [ContinuousSMul ℂ E] {κ : ℕ} {W : WeakAC.{0} U.G}
  (χ : UnitaryCharacter R.G) (γ : UnitaryCharacter A.G)

variable {P : MarkedCycle} {Q : MarkedCycle → MarkedCycle}
  {C : Associated.{0} S.G} {D : Associated.{0} U.G}

abbrev Integrals (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ : ℝ) :=
  Two.Averages S.dg A.dg (γ.twist π) J d.first d.second S.sig A.sig U.sig
    S.native.coord A.native.coord μ A.native.profile

/-- The only associated cycles assumed here are for full lifts. -/
structure Bounds (C : Associated.{0} S.G) (D : Associated.{0} U.G)
    (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ : ℝ)
    (P : MarkedCycle) (Q : MarkedCycle → MarkedCycle) : Prop where
  first : Upper C d.first (γ.twist π) P
  next : ∀ (Z : d.Integrals γ π J μ) (a : Three),
    C.has ((Symplectic.target d.first).onQuotient (Z.I.source.step 1)) a.integral →
    a.bounded P →
    Convergent S.native.geometry S.sig.kind.mult (S.sig.kind.nu S.sig.dim) U.sig.dim
      S.native.profile ((Symplectic.target d.first).onQuotient (Z.I.source.step 1))
      (Pairing.reduce (Z.I.source.form 1)) →
    Upper D d.second ((Symplectic.target d.first).onQuotient (Z.I.source.step 1)) (Q a.integral)

def Cycles (C : Associated.{0} S.G) (D : Associated.{0} U.G)
    (π : A.G →* (E →L[ℂ] E)) (J : Pairing E V) (μ : ℝ)
    (a b : Three) (P : MarkedCycle) (Q : MarkedCycle → MarkedCycle) : Prop :=
  ∃ Z : d.Integrals γ π J μ,
    Reading C d.first (Z.I.source.step 1) (γ.twist π) a P ∧
    Reading D d.second Z.I.left ((Symplectic.target d.first).onQuotient (Z.I.source.step 1))
      b (Q a.integral)

theorem read (h : d.Phases) (hs : Split S.sig A.sig U.sig κ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(κ:ℝ) - 1 < μ) (he : ∀ g, γ.val g = χ.val (d.j g))
    (hi : Positive.Irreducible (trivialFull d.ambient)) (hι : Continuous d.ι)
    (hF : Forgets D W (χ.val.comp d.ι))
    (geo : d.Bounds γ C D π J μ P Q) :
    ∃ a b, d.Cycles γ C D π J μ a b P Q ∧
    ∃ T : Tested A.dg R.dk R.native.K.subtype d.j d.ι W (coefficients π J)
        (weighted χ.val (trivialAction d.ambient)) a b P (Q a.integral),
      Moderate (RadialGrowth.weight U.native.coord) T.out := by
  have := A.right
  have := S.right
  have := A.σfinite
  have := S.σfinite
  have : CompactSpace R.native.K := R.native.compact
  have : SecondCountableTopology R.native.K :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  obtain ⟨X,hX,Z,L,H,I,_⟩ :=
    (d.normalization h).summand S.native.geometry A.native.geometry R.native.geometry
      (κ := κ) (k := S.sig.dim) (.inl ⟨hs,rfl⟩) hμ hπ (pairing hb) hb γ S.nonzero hi
  obtain ⟨a,ha⟩ := geo.first.project (Z.I.source.step 1) H.first
  have hu := ha.upper.bounded _ _ H.first
  obtain ⟨b,hb'⟩ := (geo.next Z a ha.integral hu H.tests.2.1).project Z.I.left H.last
  refine ⟨a,b,⟨Z,ha,hb'⟩,?_⟩
  obtain ⟨P',hP,hm⟩ := Z.full_integral X hX S.native.geometry L H.comparison I
  have hr := compact_of_ambient (dk := R.dk) (i := R.native.K.subtype)
    (Z.I.ambient L hX.first (laws X d.ambient d.j)) continuous_subtypeVal hP χ.val χ.cont
  have hζ : Continuous (χ.val.comp d.ι) := χ.cont.comp hι
  have ht := weighted_strong (χ.val.comp d.ι) hζ ((Symplectic.target d.second).onQuotient Z.I.left)
    (integral_strong d.second Z.I.left)
  let hp := Tested.of_quotient (j := d.j) (ι := d.ι) (i := R.native.K.subtype)
    (a := a) (b := b) (A := W) Z.I.left.form.ker hr ht (hm.weighted χ.val γ he)
    ⟨hu,hb'.upper.bounded _ _ H.last⟩ (hF hb'.integral)
  have r₀ := RadialGrowth.on_integral Z.I.left d.data.last (Margins.of_split hs hμ).last
  exact ⟨hp,RadialGrowth.twist r₀ (χ.val.comp d.ι) (fun _ ↦ χ.unit _)⟩

end Diagram

end ClassicalGroup

end InductionStep

end BMSZ.Analysis.SectionTen
