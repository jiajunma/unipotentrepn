import CombUnipotent.Analysis.NativeScalarDualMap
import CombUnipotent.Analysis.NativeStarSmooth
import CombUnipotent.Analysis.NativePresentation

/-! # Finite length and the prescribed dual on the scalar star quotient -/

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
variable {a b₀ c} (I : F.d.ScalarIntegral F.standard a b₀ c) (Z : F.d.Integrals γ π J μ)
  {r s d} (L : F.ScalarStar I (γ.twist π) J r s d)

omit [IsTopologicalAddGroup V] in
/-- Use the pairing isomorphism to transport both algebraic length
conditions. Neither quotient is replaced by a chosen globalization. -/
theorem star_contragredient (ht : F.IteratedDuals Z) (he : F.ScalarDualMap I Z L) :
    Contragredient B.target ((F.scalarStarTarget I).onQuotient L)
      ((F.scalarStarTarget I).onRight L) (Pairing.reduce L.form) := by
  obtain ⟨_,_,_,_,_,_,e,_⟩ := he
  have := Pairing.closed_kernel (A := L.form) L.continuous_form
  have := Pairing.closed_kernel (A := L.form.flip) (L.continuous_form.comp continuous_swap)
  exact ⟨ht.2.left.transport e.left e.act,ht.2.right.transport e.right e.dual,
    QuotientDual.paired _ _⟩

/-- A single statement for every nonnegative excess. The four numerical
tests, the two orders and the original topological quotient maps are
retained. The quantified integrals exist by the first conjunct. -/
def SmoothOrders (π : A.G →* (E →L[ℂ] E)) (σ : A.G →* (V →L[ℂ] V)) (J : Pairing E V)
    [ContinuousSMul ℂ V] (μ ε : ℝ) : Prop :=
  F.ScalarOrders π J μ ε ∧
  (∀ γ : UnitaryCharacter A.G, Contragredient P.source (γ.twist π) (γ.inverse.twist σ) J ∧
    ∀ Z : F.d.Integrals γ π J μ, F.IteratedDuals Z) ∧
  ∀ {a b c} (I : F.d.ScalarIntegral F.standard a b c),
    Contragredient B.large (F.scalarAction I)
      ((Symplectic.target (F.d.linearOscillator F.standard)).onRight I) (Pairing.reduce I.form) ∧
    ∀ (γ : UnitaryCharacter A.G) (Z : F.d.Integrals γ π J μ)
      {r s d} (L : F.ScalarStar I (γ.twist π) J r s d),
      F.ScalarDualMap I Z L ∧ Contragredient B.target ((F.scalarStarTarget I).onQuotient L)
        ((F.scalarStarTarget I).onRight L) (Pairing.reduce L.form)

include b in
theorem smooth_orders [ContinuousSMul ℂ V] (h : F.ScalarOrders π J μ ε) :
    F.SmoothOrders π σ J μ ε := by
  have := b.left.poly
  have := b.left.count
  have := b.right.poly
  have := b.right.count
  refine ⟨h,fun γ ↦ ⟨b.twist γ,F.iterated_duals b⟩,fun {_ _ _} I ↦
    ⟨F.d.scalar_contragredient F.standard I,?_⟩⟩
  intro γ Z r s d L
  have e := F.scalar_dual_map I Z L h.1
  exact ⟨e,F.star_contragredient I Z L (F.iterated_duals b Z) e⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.Doubling
