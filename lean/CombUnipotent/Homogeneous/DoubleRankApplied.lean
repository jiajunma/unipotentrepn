import CombUnipotent.Homogeneous.DoubleRankAssociated
import CombUnipotent.Homogeneous.DoubleRankTests

/-! # Doubling the full class of a valid filtered symbol -/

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


variable {X : Type} [AddCommGroup X] [Module (Analysis.SectionTen.Moment.Poly V) X]
  [Module ℂ X] [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly V) X]
  {K' : Type*} {ρ : K' → G} {w : K' → X →+ X}

include hc hR hG hp hn he hz in
theorem double_associated
    (hT : ∀ p ∈ middleSignatures b xs.sum, DoubleGeometric hs hu b xs p (T p))
    (hρ : Covers s ρ) (hv : Cycle.Valid s ρ (DualPart.momentDescent xs (finrank ℂ V)) w)
    {z : SYD.Cycle} (h : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).reads X z) :
    let x := associatedClass hs hρ (DualPart.momentDescent xs (finrank ℂ V)) w
    (∑ i ∈ tests b xs.sum, fullWeak (dualCover r) _
      (T i.1 (if i.2 then determinantClass hs _ x else x))) =
      doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ]
        inductionMap b.dual (kappa b xs.sum (finrank ℂ V)) z) := by
  have e := double_tests hc hR hG hp hn he hz hs hu hT (associatedClass_matching hs hρ hv)
  rw [fullWeak_associated hs hρ hv h,LinearMap.baseChange_tmul] at e
  exact e

end BMSZ.Homogeneous
