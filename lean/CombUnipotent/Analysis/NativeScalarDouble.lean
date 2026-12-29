import CombUnipotent.Analysis.NativeScalarOrders
import CombUnipotent.Analysis.NativeSplit

/-! # Corrected JAMS 7.4 and 7.11 with the explicit scalar star integral -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
open MeasureTheory RootDensity Symplectic Heisenberg QuotientDual
open Symplectic.Two ActualMargins TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {P : SchrödingerPair S A} {B : Block.System A U R}
  (F : Doubling P B)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable [PolynormableSpace ℂ E] [FirstCountableTopology E] [ContinuousSMul ℂ E]
  {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V} {μ : ℝ} {ε : ℝ} {k κ : ℕ}
  (hπ : ∀ x, Continuous fun g ↦ π g x)
  (hb : Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J)

include hπ

include hb in
/-- All four tests and the equivariant isomorphism (7.7) for each
realization of the iterated integrals and of the scalar star integral. -/
theorem proposition_7_4_scalar
    (hd : 0 < ActualMargins.first S.sig A.sig μ)
    (he : 0 < ActualMargins.second S.sig A.sig U.sig)
    (hj : S.sig.kind.delta < ActualMargins.first S.sig A.sig μ +
      ActualMargins.second S.sig A.sig U.sig) :
    F.ScalarOrders π J μ 0 :=
  F.scalar_orders hπ (F.proposition_7_4 hπ hb hd he hj)

theorem shifted_scalar (hε : 0 ≤ ε) (he : ε < ActualMargins.second S.sig A.sig U.sig)
    (h : Convergent A.native.geometry A.sig.kind.mult
      (A.sig.kind.nu A.sig.dim + loss S.sig.kind.delta (ActualMargins.second S.sig A.sig U.sig - ε))
      S.sig.dim A.native.profile π J) :
    ∃ μ, Bounded A.native.geometry A.sig.kind.mult μ A.native.profile π J ∧
      F.ScalarOrders π J μ ε := by
  obtain ⟨η,hη,ho⟩ := F.shifted hπ hε he h
  exact ⟨η,hη,F.scalar_orders hπ ho⟩

include hb in
theorem lemma_7_11_scalar (ha : Appears S.sig A.sig U.sig k κ) (hμ : -(κ : ℝ) - 1 < μ) :
    F.ScalarOrders π J μ 0 ∧
    (S.sig.dim + 2 = k ∨ strictExtra S.sig.kind κ < μ →
      F.ScalarOrders π J μ S.sig.kind.extra) := by
  obtain ⟨ho,hx⟩ := F.lemma_7_11 hπ hb ha hμ
  exact ⟨F.scalar_orders hπ ho,fun h ↦ F.scalar_orders hπ (hx h)⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
