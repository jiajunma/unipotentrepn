import CombUnipotent.Analysis.SymplecticZeta
import CombUnipotent.Analysis.SymplecticCenter

/-! # The tensor identity of Section 7.1 from Lemma 6.2 -/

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

variable (F : Realization B C O dh dg S T U R t r u s Ξ Ξ' Ξ₀)

/-- Lemma 6.2 in the chosen adapted frame. -/
def Normalized {A : Defining S t} {X : Defining T r}
    (B : Oscillator (H × G) l) (a : CompactLine A) (b : CompactLine X) : Prop :=
  ∀ h ∈ Kernel.compact A.data.rep, ∀ g ∈ Kernel.compact X.data.rep,
    (B.atPoint (h,g)).op (Vacuum.vector l) = zeta a b h g • Vacuum.vector l

omit [MeasurableSpace G] [MeasurableSpace H] in
theorem Normalized.value {A : Defining S t} {X : Defining T r}
    {a : CompactLine A} {b : CompactLine X} (e : Normalized B a b)
    {h : H} {g : G} (hh : h ∈ Kernel.compact A.data.rep) (hg : g ∈ Kernel.compact X.data.rep) :
    B.vacuum (h,g) = zeta a b h g := by
  rw [Oscillator.vacuum_eq,e _ hh _ hg,pairing_wave,map_smul,inner_smul_right,← pairing_wave,
    Heisenberg.unit,mul_one]

/-- Each compact character is specified separately as in Section 4.3.
The product relation in the tensor identity is a conclusion. -/
structure Normalization (j : G →* L) (ι : Y →* L) where
  middle : Function.Surjective F.middle.data.rep
  linear : R.kind ≠ .M → Function.Injective F.large.data.rep
  blocks : Blocks F.src F.tgt F.large j ι
  a : CompactLine F.middle
  b : CompactLine F.src
  c : CompactLine F.tgt
  d : CompactLine F.large
  first : Normalized B a b
  last : Normalized C c a
  doubled : Normalized O d a

variable {F}

omit [MeasurableSpace L] in
def Normalization.data (N : Normalization F j ι)
    (ht : T.kind = S.kind.dual) (hu : U.kind = S.kind.dual) : SumData F j ι where
  src := N.blocks.src
  tgt := N.blocks.tgt
  middle := N.middle
  commute := N.blocks.commute N.d N.b F.ambient N.linear
  space := N.blocks.space
  blocks := N.blocks.diagonal
  character g hg y hy h hh := by
    rw [N.doubled.value (N.blocks.compact hg hy) hh,N.first.value hh hg,N.last.value hy hh]
    exact zeta_product _ _ _ _ N.blocks F.ambient ht hu hg hy hh

omit [MeasurableSpace L] in
theorem Normalization.tensor (N : Normalization F j ι) (h : Margins S T U μ) :
    ∃ X : Product l m ≃L[ℂ] Model n, Splits X O B C j ι :=
  (N.data h.start h.stop).tensor h

omit [MeasurableSpace L] in
theorem Normalization.fixed (N : Normalization F j ι) (hb : R.p = R.q)
    {h : H} (hh : h ∈ Kernel.compact F.middle.data.rep) :
    (O.atPoint (1,h)).op (Vacuum.vector n) = Vacuum.vector n := by
  rw [N.doubled _ (Kernel.compact F.large.data.rep).one_mem _ hh,zeta_one_balanced _ _ hb,one_smul]

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [BorelSpace G] [BorelSpace H] [BorelSpace L]
  [SecondCountableTopology G] [SecondCountableTopology L]
  [SFinite dh] [SFinite dg] [MeasurableMul H] [MeasurableMul G]
  [dh.IsMulRightInvariant] [dg.IsMulRightInvariant]

theorem Normalization.proposition_7_4 (P : Normalization F j ι) (h : Margins S T U μ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) :
    ∃ (X : Product l m ≃L[ℂ] Model n) (hX : Splits X O B C j ι),
      Corrected (U := U) X d d' d₀ hX dh dg π J μ Ξ Ξ' Ξ₀ := by
  obtain ⟨X,hX⟩ := P.tensor h
  exact ⟨X,hX,F.proposition_7_4 X hX d d' d₀ h hπ hJ hf⟩

theorem Normalization.split [ContinuousSMul ℂ E] {κ : ℕ} (P : Normalization F j ι)
    (h : Split S T U κ) (hμ : -(κ:ℝ)-1 < μ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) (χ : UnitaryCharacter G) :
    ∃ (X : Product l m ≃L[ℂ] Model n) (hX : Splits X O B C j ι),
      Corrected (U := U) X d d' d₀ hX dh dg (χ.twist π) J μ Ξ Ξ' Ξ₀ :=
  P.proposition_7_4 d d' d₀ (Margins.of_split h hμ) (χ.strong π hπ) hJ
    ((χ.bounded π J).mpr hf)

end Two
end BMSZ.Analysis.Symplectic
