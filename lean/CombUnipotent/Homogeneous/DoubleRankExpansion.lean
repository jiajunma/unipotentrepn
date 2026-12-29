import CombUnipotent.Homogeneous.DoubleRankWeak
import CombUnipotent.Homogeneous.DoubleRankMember

/-! # Expansion of the scalar extension of signed induction over the doubled orbit -/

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

include hc hR hG hp hn he hz in
/-- All terms of the right side are accounted for on the fixed
target space, even if the column presentation has extra zeros. -/
theorem induced_expansion (hs : AC.ClassicalCover s)
    (x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V))) :
    (inductionMap b.dual (kappa b xs.sum (finrank ℂ V))).baseChange ℂ (fullWeak s _ x) =
      ∑ l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points,
        (∑ i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points,
          (inductionMap b.dual (kappa b xs.sum (finrank ℂ V)) (Finsupp.single i.val 1) l.val : ℂ) *
            orbitRank s i x) • weakAtom l.val := by
  let I := inductionMap b.dual (kappa b xs.sum (finrank ℂ V))
  have hv (i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points) :
      I.baseChange ℂ (weakAtom i.val) =
        ∑ l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points,
          (I (Finsupp.single i.val 1) l.val : ℂ) • weakAtom l.val := by
    unfold weakAtom
    rw [LinearMap.baseChange_tmul]
    exact cycle_expansion _ _ fun _ hv ↦ induced_supported hc hR hG hp hn he hz i hv
  dsimp only [I] at hv
  rw [fullWeak_expansion hs,map_sum]
  simp only [map_smul,hv,Finset.smul_sum,smul_smul,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]

end BMSZ.Homogeneous
