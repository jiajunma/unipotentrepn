import CombUnipotent.Analysis.SymplecticConclusions
import CombUnipotent.Analysis.SymplecticMargins

/-! # The general corrected double lift and its split range -/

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
  (X : Product l m ≃L[ℂ] Model n)
  {j : G →* L} {ι : Y →* L} (hsplit : Splits X O B C j ι)

variable {α β γ : Type*} (d : RadialPolynomial.Geometry t α)
  (d' : RadialPolynomial.Geometry r β) (d₀ : RadialPolynomial.Geometry s γ)

universe v₁ v₂ v₃ v₄

/-- The three defining representations, the ambient group, the two polar
formulas and the three spherical estimates. No estimates on oscillators,
lifted coefficients or double integrals enter here. -/
structure Realization (B : Oscillator (H × G) l) (C : Oscillator (Y × H) m)
    (O : Oscillator (L × H) n) (dh : Measure H) (dg : Measure G)
    (S T U R : Signature) (t : H → Coord S.rank) (r : G → Coord T.rank)
    (u : Y → Coord U.rank) (s : L → Coord R.rank)
    (Ξ : Coord S.rank → ℝ) (Ξ' : Coord T.rank → ℝ) (Ξ₀ : Coord R.rank → ℝ) where
  middle : Defining.{v₁} S t
  src : Defining.{v₂} T r
  tgt : Defining.{v₃} U u
  large : Defining.{v₄} R s
  first : DualPair middle src B
  last : DualPair tgt middle C
  doubled : DualPair large middle O
  ambient : ActualExtension.Ambient T U R
  polar : Formula S t dh
  polar' : Formula T r dg
  ht : Measurable t
  hr : Measurable r
  spherical : HC S.kind.alpha S.kind.beta (S.kind.nu S.dim) Ξ
  spherical' : HC T.kind.alpha T.kind.beta (T.kind.nu T.dim) Ξ'
  spherical₀ : HC R.kind.alpha R.kind.beta (R.kind.nu R.dim) Ξ₀

variable (F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀)

def Corrected [PolynormableSpace ℂ E] [FirstCountableTopology E]
    (hsplit : Splits X O B C j ι) (dh : Measure H) (dg : Measure G)
    (π : G →* (E →L[ℂ] E)) (J : Pairing E V) (μ : ℝ)
    (Ξ : Coord S.rank → ℝ) (Ξ' : Coord T.rank → ℝ) (Ξ₀ : Coord R.rank → ℝ) : Prop :=
  ∃ (Z : Averages dh dg π J B C S T U t r μ Ξ')
      (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t)),
    Conclusions X Z hsplit D d d' d₀ Ξ Ξ₀

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [BorelSpace G] [BorelSpace H] [BorelSpace L]
  [SecondCountableTopology G] [SecondCountableTopology L]
  [SFinite dh] [SFinite dg] [MeasurableMul H] [MeasurableMul G]
  [dh.IsMulRightInvariant] [dg.IsMulRightInvariant]

include F

theorem Realization.proposition_7_4 (h : Margins S T U μ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) :
    Corrected (U := U) X d d' d₀ hsplit dh dg π J μ Ξ Ξ' Ξ₀ := by
  obtain ⟨Z⟩ := construct h F.polar F.polar' F.spherical F.spherical'
    F.ht F.hr d' hπ hJ hf (F.first.frames h.start) (F.last.frames h.last) F.tgt.data.identity
  obtain ⟨D⟩ := ambient_control X h F.ambient (F.doubled.equalFrames (ambient_copies h F.ambient))
  exact ⟨Z,D,Z.conclusions X hsplit D d d' d₀ h F.ambient F.polar F.polar'
    F.spherical F.spherical' F.spherical₀⟩

variable {κ : ℕ} [ContinuousSMul ℂ E]

theorem Realization.split (h : Split S T U κ) (hμ : -(κ:ℝ)-1 < μ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) (χ : UnitaryCharacter G) :
    Corrected (U := U) X d d' d₀ hsplit dh dg (χ.twist π) J μ Ξ Ξ' Ξ₀ :=
  F.proposition_7_4 X hsplit d d' d₀ (Margins.of_split h hμ) (χ.strong π hπ) hJ
    ((χ.bounded π J).mpr hf)

theorem Realization.smaller {A : Signature}
    (h : Split A T U κ) (hμ : -(κ:ℝ)-1 < μ) (ha : A.kind = .Cstar)
    (hs : S.kind = .Cstar) (he : S.dim + 2 = A.dim)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) (χ : UnitaryCharacter G) :
    ∃ (Z : Averages dh dg (χ.twist π) J B C S T U t r μ Ξ')
        (D : Controlled (coeff X O) (ambientRate S T U (R := R) s t)),
      Conclusions X Z hsplit D d d' d₀ Ξ Ξ₀ ∧
      Convergent d S.kind.mult (S.kind.nu S.dim + S.kind.extra) U.dim Ξ
        ((target B).onQuotient (Z.I.source.step 1)) (Pairing.reduce (Z.I.source.form 1)) := by
  obtain ⟨h₁,h₂⟩ := Margins.smaller h hμ ha hs he
  obtain ⟨Z,D,H⟩ := F.proposition_7_4 X hsplit d d' d₀ h₁ (χ.strong π hπ) hJ
    ((χ.bounded π J).mpr hf)
  exact ⟨Z,D,H,_,h₂,H.bound⟩

end Two
end BMSZ.Analysis.Symplectic
