import CombUnipotent.Analysis.SymplecticTheorem
import CombUnipotent.Analysis.SymplecticSumMotion

/-! # The double lift from the orthogonal sum of defining spaces -/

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

/-- Only the defining spaces, commuting embeddings, surjectivity of
the covering projections and the compact character normalization. -/
structure SumData (j : G →* L) (ι : Y →* L) where
  src : Function.Surjective F.src.data.rep
  tgt : Function.Surjective F.tgt.data.rep
  middle : Function.Surjective F.middle.data.rep
  commute : ∀ g y, Commute (j g) (ι y)
  space : OrthogonalSum F.large.space F.src.space F.tgt.space
  blocks : ∀ g y, space.Diagonal (F.large.data.rep (j g * ι y))
    (F.src.data.rep g) (F.tgt.data.rep y)
  character : ∀ g ∈ Kernel.compact F.src.data.rep, ∀ y ∈ Kernel.compact F.tgt.data.rep,
    ∀ h ∈ Kernel.compact F.middle.data.rep,
      O.vacuum (j g * ι y,h) = B.vacuum (h,g) * C.vacuum (y,h)

variable {F}

omit [MeasurableSpace L] in
theorem SumData.tensor (P : SumData F j ι) (h : Margins S T U μ) :
    ∃ X : Product l m ≃L[ℂ] Model n, Splits X O B C j ι := by
  let A := Kernel.standard (P.space.dimension _ _ _
    F.first.basis F.last.basis F.doubled.basis)
  obtain ⟨k,hk⟩ := OrthogonalSum.rotation A P.space _ _ _
    F.first.basis F.last.basis F.doubled.basis
  let T := OrthogonalSum.rotate k
  have he := Kernel.change_vacuum T O (CompactFrame.action_fixed k)
  refine ⟨_,Kernel.undo_change T (X := Kernel.identify A) ?_⟩
  refine Kernel.tensor_restriction A
    (Kernel.determines_of_surjective _ P.src) (Kernel.determines_of_surjective _ P.tgt)
    (Kernel.determines_of_surjective _ P.middle) P.commute ?_ ?_ ?_
  · exact fun g y z ↦ OrthogonalSum.motion A P.space _ _ _ F.first.basis
      F.last.basis F.doubled.basis k hk F.first.implements F.last.implements
      F.doubled.implements (P.blocks g y) z
  · intro z
    rw [he]
    have hb := Oscillator.vacuum_lower (F.doubled.equalFrames (ambient_copies h F.ambient)) z
    exact norm_pos_iff.mp (lt_of_lt_of_le (Real.exp_pos _) hb)
  · intro g hg y hy z hz
    rw [he]
    exact P.character g hg y hy z hz

variable [PolynormableSpace ℂ E] [FirstCountableTopology E]
  [BorelSpace G] [BorelSpace H] [BorelSpace L]
  [SecondCountableTopology G] [SecondCountableTopology L]
  [SFinite dh] [SFinite dg] [MeasurableMul H] [MeasurableMul G]
  [dh.IsMulRightInvariant] [dg.IsMulRightInvariant]

theorem SumData.proposition_7_4 (P : SumData F j ι) (h : Margins S T U μ)
    (hπ : ∀ x, Continuous fun g ↦ π g x)
    (hJ : Continuous fun p : E × V ↦ J p.1 p.2)
    (hf : Bounded d' T.kind.mult μ Ξ' π J) :
    ∃ (X : Product l m ≃L[ℂ] Model n) (hX : Splits X O B C j ι),
      Corrected (U := U) X d d' d₀ hX dh dg π J μ Ξ Ξ' Ξ₀ := by
  obtain ⟨X,hX⟩ := P.tensor h
  exact ⟨X,hX,F.proposition_7_4 X hX d d' d₀ h hπ hJ hf⟩

theorem SumData.split [ContinuousSMul ℂ E] {κ : ℕ} (P : SumData F j ι)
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
