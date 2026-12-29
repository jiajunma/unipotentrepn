import CombUnipotent.Homogeneous.DoubleRankTotal
import CombUnipotent.Analysis.IntegralTenth

/-! # Separate geometric terms in the test family of Section 10.2 -/

noncomputable section
namespace BMSZ.Homogeneous
open Module LinearMap Cayley.KS Analysis.SectionTen.Moment OrbitFibre.Regular Cycle
open Analysis.SectionTen ClassicalSpace ClassicalSpace.PolarOrbit Orbit OrbitFibre.Polarized
open ClassicalSpace.PolarOrbit.Infinitesimal Graded
open scoped Classical Fibres TensorProduct
open Stabilizer SYD AC.Bundles

variable {V W U G H K : Type} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [Group G] [Group H] [Group K]
  {C : ClassicalSpace V} {P : ClassicalSpace W} {R : ClassicalSpace U}
  {s : Cover G C} {t : Cover H P} {r : Cover K R}
  {xs ys zs : DualPart} {b : Analysis.Kind}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ U]
  (hc : Realizes C b.dual) (hR : Realizes R b.dual)
  (hG : Good b xs (finrank ℂ V)) (hp : Partition (Orbit.orthogonal b) xs)
  (hn : 2 ≤ xs.sum) (he : quaternionic b → xs.sum % 2 = 0)
  (hz : R.gradingSignature = C.gradingSignature + eqPair (kappa b xs.sum (finrank ℂ V)))
  (hs : AC.ClassicalCover s) (hu : AC.ClassicalCover r)
  {T : Signs → DoubleMap s r b xs}

theorem test_member {p : Signs × Bool} (h : p ∈ tests b xs.sum) :
    p.1 ∈ middleSignatures b xs.sum := by
  unfold tests at h
  unfold middleSignatures
  split at h
  next ht => rw [ite_eq_left ht]; exact (Finset.mem_product.mp h).1
  next ht => rw [ite_eq_right ht]; exact (Finset.mem_product.mp h).1

theorem sum_double_tests (T : Signs → DoubleMap s r b xs)
    (x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V))) :
    (∑ i ∈ tests b xs.sum, T i.1 (if i.2 then determinantClass hs _ x else x)) =
      ∑ p ∈ middleSignatures b xs.sum, T p (testedSource b hs _ x) := by
  cases b <;> simp [tests,middleSignatures,testedSource,oddFree]

include hc hR hG hp hn he hz in
/-- T6 with each individual index of the doubling identity,
including both determinant translates at the common signature. -/
theorem double_tests (hT : ∀ p ∈ middleSignatures b xs.sum, DoubleGeometric hs hu b xs p (T p))
    {x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V))}
    (hx : x ∈ matchingSector hs _) :
    (∑ i ∈ tests b xs.sum, fullWeak (dualCover r) _
      (T i.1 (if i.2 then determinantClass hs _ x else x))) =
      doubleFactor b •
        (inductionMap b.dual (kappa b xs.sum (finrank ℂ V))).baseChange ℂ (fullWeak s _ x) := by
  rw [← map_sum,sum_double_tests,map_sum]
  exact double_weak hc hR hG hp hn he hz hs hu hT hx

include hG in
theorem double_tests_opposite
    (hT : ∀ p ∈ middleSignatures b xs.sum, DoubleGeometric hs hu b xs p (T p))
    {x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V))}
    (hx : x ∈ oppositeSector hs _) {i : Signs × Bool} (hi : i ∈ tests b xs.sum) :
    T i.1 (if i.2 then determinantClass hs _ x else x) = 0 := by
  obtain ⟨h,h'⟩ := DoubleGeometric.opposite hG hs hu (hT i.1 (test_member hi)) hx
  split <;> assumption

end BMSZ.Homogeneous
