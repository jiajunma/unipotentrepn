import CombUnipotent.Analysis.NativeScalarStar
import CombUnipotent.Analysis.NativeReversedStar

/-! # The map in JAMS (7.7) on representatives of the triple tensor -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
open MeasureTheory RootDensity Symplectic Heisenberg QuotientDual
open Symplectic.Two ActualMargins TensorIdentification
attribute [local instance] Two.model_poly CompletedTensor.polynormable
  polynormable_quotient CompletedTensor.first_countable first_quotient

variable {S A U R : ClassicalGroup} {P : SchrödingerPair S A} {B : Block.System A U R}
  (F : Doubling P B) {a b c} (I : F.d.ScalarIntegral F.standard a b c)
  {E V : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]

variable [ContinuousSMul ℂ E]
  {π : A.G →* (E →L[ℂ] E)} {J : Pairing E V} {μ : ℝ} {γ : UnitaryCharacter A.G}
  (Z : F.d.Integrals γ π J μ) {r s d} (L : F.ScalarStar I (γ.twist π) J r s d)

/-- Comparison directly with the quotient of (7.4). The map from
the inner ambient quotient is fixed by the tensor splitting X. -/
def ScalarMap : Prop :=
  ∃ (X : Product P.dim F.m ≃L[ℂ] Model F.n)
      (f : Z.I.target.Left 1 ≃L[ℂ] (_ ⧸ I.form.ker)),
    Splits X F.d.ambient F.d.first F.d.second B.j B.ι ∧
    (∀ u, f (Z.I.target.proj 1 u) = I.form.ker.mkQ (pureTensor 1 (X u))) ∧
    ∃ ψ : Z.I.LeftLift ≃L[ℂ] (_ ⧸ L.form.ker),
    (∀ z, ψ (Z.I.left.form.ker.mkQ (Z.I.fromLeft z)) =
      L.form.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E) f.toContinuousLinearMap
        (Z.I.fromRight z))) ∧
    ∀ k x, ψ ((Symplectic.target F.d.second).onQuotient Z.I.left k x) =
      (F.scalarStarTarget I).onQuotient L k (ψ x)

theorem scalar_map (h : F.d.Reverse F.standard I Z) : F.ScalarMap I Z L := by
  obtain ⟨X,hX,D,H,_⟩ := h
  let M := Z.I.ambient D hX.first (laws X F.d.ambient F.d.j)
  obtain ⟨e,he,_⟩ := F.d.scalar_equiv F.standard X M I
  have hs : Splits X F.d.ambient F.d.first F.d.second B.j B.ι := by
    rw [← F.source,← F.target]
    exact hX
  refine ⟨X,e.left,hs,he,?_⟩
  exact Z.reverse_star X hX D H.comparison e
    (QuotientDual.paired (Symplectic.target (F.d.linearOscillator F.standard)) I)
    F.source F.target B.commute L

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
