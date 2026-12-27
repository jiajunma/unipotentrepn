import CombUnipotent.Analysis.IntegralCompactStone

/-! # Detecting continuous functions constant on the fibres of a compact matrix cover -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

variable {ι K : Type*} (a : K → ι → ℂ) (j : ι → ι)
  (hj : ∀ i k, a k (j i) = conj (a k i))
variable [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K]
  [OpensMeasurableSpace K] (dk : Measure K) [IsFiniteMeasure dk] [dk.IsOpenPosMeasure]
  (ha : Continuous a)

include ha hj in
theorem detect {f : K → ℂ} (hc : Continuous f) (he : Function.FactorsThrough f a)
    (h : ∀ p : MvPolynomial ι ℂ, (∫ k, eval (a k) p * f k ∂dk) = 0) :
    f = 0 := by
  let π : C(K,Set.range a) := ⟨_,ha.rangeFactorization⟩
  have hπ : Topology.IsQuotientMap π :=
    π.continuous.isClosedMap.isQuotientMap π.continuous Set.rangeFactorization_surjective
  have : CompactSpace (Set.range a) := isCompact_iff_compactSpace.mp (isCompact_range ha)
  let g : C(K,ℂ) := ⟨fun k ↦ conj (f k),hc.star⟩
  have hg : Function.FactorsThrough g π := by
    intro x y h
    exact congrArg conj (he (congrArg Subtype.val h))
  have hm : hπ.lift g hg ∈ closure (algebra a j hj : Set C(Set.range a,ℂ)) := by
    change _ ∈ (algebra a j hj).topologicalClosure
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      (separates a j hj)]
    trivial
  have hl := isClosed_eq ((OpenCell.Kernels.continuous_pair (dk := dk) hc).comp
    (ContinuousMap.continuous_precomp π (Z := ℂ))) (continuous_const (y := (0:ℂ)))
  have hs : (algebra a j hj : Set C(Set.range a,ℂ)) ⊆
      {q : C(Set.range a,ℂ) | (∫ k, q.comp π k * f k ∂dk) = 0} := by
    rintro q ⟨p,hp⟩
    change (∫ k, q (π k) * f k ∂dk) = 0
    simp only [← hp]
    exact h p
  have hz := closure_minimal hs hl hm
  change (∫ k, (hπ.lift g hg).comp π k * f k ∂dk) = 0 at hz
  rw [hπ.lift_comp] at hz
  exact square_zero dk hc hz

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
