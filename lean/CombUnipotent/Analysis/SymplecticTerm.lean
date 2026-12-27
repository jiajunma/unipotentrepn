import CombUnipotent.Analysis.SymplecticTransfer
import CombUnipotent.Analysis.StarCompactTwist
import CombUnipotent.Analysis.QuotientDualGenerated

/-! # The identification for every term in the Rallis decomposition -/

noncomputable section
namespace BMSZ.Analysis.Symplectic
open MeasureTheory Heisenberg RootDensity QuotientDual Topology

variable {l m n : ℕ} {G H L Y : Type*}
  [Group G] [Group H] [Group L] [Group Y]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L] [TopologicalSpace Y]
  {K K' K₀ : Type*} [TopologicalSpace K] [TopologicalSpace K'] [TopologicalSpace K₀]
  {S T U R : Signature} {t : H → Coord S.rank} {r : G → Coord T.rank}
  {u : Y → Coord U.rank} {s : L → Coord R.rank}
  {B : Oscillator (H × G) l} {C : Oscillator (Y × H) m} {O : Oscillator (L × H) n}
open Real (exp)
open QuotientDual ActualMargins

variable [MeasurableSpace H] [MeasurableSpace G] {dh : Measure H} {dg : Measure G}
  {E V : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {Ξ : Coord S.rank → ℝ} {Ξ' : Coord T.rank → ℝ} {μ : ℝ}
  {π : G →* (E →L[ℂ] E)} {J : Pairing E V}

namespace Two

attribute [local instance] model_poly CompletedTensor.polynormable

open Heisenberg.TensorIdentification

variable [MeasurableSpace L] {Ξ₀ : Coord R.rank → ℝ}
  {j : G →* L} {ι : Y →* L}

variable {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
  (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)

variable {F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀}
  (N : Normalization F j ι)

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [BorelSpace G] [BorelSpace H] [BorelSpace L]
  [SecondCountableTopology G] [SecondCountableTopology L]
  [SFinite dh] [SFinite dg] [MeasurableMul H] [MeasurableMul G]
  [dh.IsMulRightInvariant] [dg.IsMulRightInvariant]


open StarExact StarExact.IntegralTests

attribute [local instance] polynormable_quotient

variable [ContinuousSMul ℂ E] [IsTopologicalAddGroup V] {k κ : ℕ}

include N d d₀ in
/-- The input twist on G and output twist on Y are the restrictions
of the same character. Take the determinant or the trivial character. -/
theorem Normalization.term (h : Appears S T U k κ) (hμ : -(κ:ℝ)-1 < μ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) (χ : L →* ℂ)
    (γ' : UnitaryCharacter G) (he : ∀ g, γ'.val g = χ (j g))
    (hn : dh ≠ 0) (hi : Positive.Irreducible (trivialFull O)) :
    ∃ (Z : Averages dh dg (γ'.twist π) J B C S T U t r μ Ξ')
        (P : Pairing (Full (source O)) (Z.I.target.Right 1))
        (R' : L → Z.I.target.Right 1 →L[ℂ] Z.I.target.Right 1),
      Projects B (Z.I.source.step 1) (γ'.twist π) ∧
      Projects C Z.I.left ((target B).onQuotient (Z.I.source.step 1)) ∧
      QuotientDual.Paired (weighted χ (trivialAction O)) R' P ∧
      Presents dg (coefficients π J) P
        (fun g ↦ weighted χ (trivialAction O) (j g))
        (fun y ↦ weighted χ (trivialAction O) (ι y))
        (weighted (χ.comp ι) ((target C).onQuotient Z.I.left)) := by
  obtain ⟨X,hX,Z,D,A,I,_⟩ := N.summand d d' d₀ h hμ hπ hJ hf γ' hn hi
  obtain ⟨P,hP,hm⟩ := Z.full_integral X hX d D A.comparison I
  exact ⟨Z,P,_,A.first,A.last,weighted_paired χ hP,hm.weighted χ γ' he⟩

end Two
end BMSZ.Analysis.Symplectic
