import CombUnipotent.Analysis.NativeScalarCategory
import CombUnipotent.Analysis.NativeScalarDouble

/-! # The comparison (7.7) with both smooth duals and the admissible parameters -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
open MeasureTheory QuotientDual RootDensity Symplectic Heisenberg
open Two ActualMargins
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {P : SchrödingerPair S A}
  {B : Block.System A U R} (F : Doubling P B)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℂ E]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {γ : UnitaryCharacter A.G} {μ ε : ℝ}
  (b : Contragredient P.source π σ J)
variable [ContinuousSMul ℂ V] {k κ : ℕ}
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)

include b

include hb in
/-- Proposition 7.4 for a smooth contragredient pair, with the two
maps of (7.7) preserving the reduced pairing. -/
theorem proposition_7_4_smooth
    (hd : 0 < ActualMargins.first S.sig A.sig μ)
    (he : 0 < ActualMargins.second S.sig A.sig U.sig)
    (hj : S.sig.kind.delta < ActualMargins.first S.sig A.sig μ +
      ActualMargins.second S.sig A.sig U.sig) :
    F.SmoothOrders π σ J μ 0 := by
  have := b.left.poly
  have := b.left.count
  exact F.smooth_orders b (F.proposition_7_4_scalar b.left.strong hb hd he hj)

/-- The shifted statement with the same exponent witness for the
coefficient bound, the four estimates and the two quotient pairings. -/
theorem shifted_smooth (hε : 0 ≤ ε) (he : ε < ActualMargins.second S.sig A.sig U.sig)
    (h : Convergent A.native.geometry A.sig.kind.mult
      (A.sig.kind.nu A.sig.dim + loss S.sig.kind.delta (ActualMargins.second S.sig A.sig U.sig - ε))
      S.sig.dim A.native.profile π J) :
    ∃ μ, Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J ∧
      F.SmoothOrders π σ J μ ε := by
  have := b.left.poly
  have := b.left.count
  obtain ⟨η,hη,ho⟩ := F.shifted_scalar b.left.strong hε he h
  exact ⟨η,hη,F.smooth_orders b ho⟩

include hb in
/-- Lemma 7.11, with the separate extra test at size k. -/
theorem lemma_7_11_smooth (ha : Appears S.sig A.sig U.sig k κ) (hμ : -(κ : ℝ) - 1 < μ) :
    F.SmoothOrders π σ J μ 0 ∧
    (S.sig.dim + 2 = k ∨ strictExtra S.sig.kind κ < μ →
      F.SmoothOrders π σ J μ S.sig.kind.extra) := by
  have := b.left.poly
  have := b.left.count
  obtain ⟨ho,hx⟩ := F.lemma_7_11_scalar b.left.strong hb ha hμ
  exact ⟨F.smooth_orders b ho,fun h ↦ F.smooth_orders b (hx h)⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block.System
open RootDensity Symplectic Two ActualMargins QuotientDual
variable {A U R : ClassicalGroup}
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℂ E] [ContinuousSMul ℂ V]
  {π : A.G →* (E →L[ℂ] E)} {σ : A.G →* (V →L[ℂ] V)} {J : Pairing E V}
  {μ : ℝ} {k κ : ℕ}

/-- For every allowed middle signature, construct one normalized diagram
on the prescribed blocks that works for all twists and the two tests. -/
theorem all_summands_smooth (B : Block.System A U R) (b : Contragredient B.source π σ J)
    (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)
    (hμ : -(κ : ℝ) - 1 < μ) (s : Signature) (ha : Appears s A.sig U.sig k κ) :
    ∃ (P : SchrödingerPair (standardGroup s) A) (F : Doubling P B),
      F.SmoothOrders π σ J μ 0 ∧
      (s.dim + 2 = k ∨ strictExtra s.kind κ < μ →
        F.SmoothOrders π σ J μ s.kind.extra) := by
  have := b.left.poly
  have := b.left.count
  obtain ⟨P,F,ho,hx⟩ := B.all_summands b.left.strong hb hμ s ha
  exact ⟨P,F,F.smooth_orders b (F.scalar_orders b.left.strong ho),
    fun h ↦ F.smooth_orders b (F.scalar_orders b.left.strong (hx h))⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Block.System
