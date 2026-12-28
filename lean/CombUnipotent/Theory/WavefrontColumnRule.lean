import CombUnipotent.Theory.WavefrontColumnProfiles

/-! # The one-group character on finite-rank operators -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal

/-- If convolution is a given finite sum of operators of rank one, the
character takes its elementary finite trace. The scalar identity can be
verified on any separating family of continuous linear forms. -/
def FiniteRule {G : Type} [Group G] [MeasurableSpace G] (μ : Measure G)
    (D : CharacterSpace G) (π : Action G) : Prop :=
  ∀ (f : D.test) (I : Type) (_ : Fintype I) (v : I → π.V) (d : I → π.V →L[ℂ] ℂ),
    ∀ (S : Set (π.V →L[ℂ] ℂ)), (∀ x, (∀ L ∈ S, L x = 0) → x = 0) →
      (∀ x, ∀ L ∈ S, (∫ g, f.val g * L (π.act g x) ∂μ) = ∑ i, d i x * L (v i)) →
      D.trace π f = ∑ i, d i (v i)

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
