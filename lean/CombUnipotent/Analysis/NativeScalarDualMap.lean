import CombUnipotent.Analysis.NativeBothDuals
import CombUnipotent.Analysis.NativePairedStar

/-! # The two intertwiners in the scalar comparison (7.7) -/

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
open TensorIdentification
variable {a b₀ c} (I : F.d.ScalarIntegral F.standard a b₀ c) (Z : F.d.Integrals γ π J μ)
  {r s d} (L : F.ScalarStar I (γ.twist π) J r s d)

/-- The comparison on the original pairing, with both maps specified
on representatives and the action of the remaining group on both sides. -/
def ScalarDualMap : Prop :=
  ∃ (X : Product P.dim F.m ≃L[ℂ] Model F.n)
      (f : Z.I.target.Left 1 ≃L[ℂ] (_ ⧸ I.form.ker))
      (g : Z.I.target.Right 1 ≃L[ℂ] (_ ⧸ I.form.flip.ker)),
    Splits X F.d.ambient F.d.first F.d.second B.j B.ι ∧
    (∀ u, f (Z.I.target.proj 1 u) = I.form.ker.mkQ (pureTensor 1 (X u))) ∧
    (∀ v, g (Z.I.target.projDual 1 v) = I.form.flip.ker.mkQ (pureTensor 1 (dual X v))) ∧
    ∃ e : PairedEquiv ((Symplectic.target F.d.second).onQuotient Z.I.left)
        ((Symplectic.target F.d.second).onRight Z.I.left) (Pairing.reduce Z.I.left.form)
        ((F.scalarStarTarget I).onQuotient L) ((F.scalarStarTarget I).onRight L)
        (Pairing.reduce L.form),
      (∀ z, e.left (Z.I.left.form.ker.mkQ (Z.I.fromLeft z)) =
        L.form.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ E) f.toContinuousLinearMap
          (Z.I.fromRight z))) ∧
      ∀ w, e.right (Z.I.left.form.flip.ker.mkQ (Z.I.fromLeftDual w)) =
        L.form.flip.ker.mkQ (CompletedTensor.map (ContinuousLinearMap.id ℂ V)
          g.toContinuousLinearMap (Z.I.fromRightDual w))

theorem scalar_dual_map [PolynormableSpace ℂ E] [FirstCountableTopology E]
    [PolynormableSpace ℂ V] [FirstCountableTopology V] (h : F.d.BothOrders F.standard π J μ ε) :
    F.ScalarDualMap I Z L := by
  obtain ⟨X,hX,D,H⟩ := ((h.1 γ).2.2 Z).1.1
  let M := Z.I.ambient D hX.first (laws X F.d.ambient F.d.j)
  obtain ⟨e,he,hf⟩ := F.d.scalar_equiv F.standard X M I
  have hs : Splits X F.d.ambient F.d.first F.d.second B.j B.ι := by
    rw [← F.source,← F.target]
    exact hX
  refine ⟨X,e.left,e.right,hs,he,hf,?_⟩
  exact Z.paired_star X hX D H.comparison e
    (QuotientDual.paired (Symplectic.target (F.d.linearOscillator F.standard)) I)
    F.source F.target B.commute L

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
