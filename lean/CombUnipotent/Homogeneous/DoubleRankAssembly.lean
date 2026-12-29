import CombUnipotent.Homogeneous.DoubleRankExpansion
import CombUnipotent.Homogeneous.DoubleRankWeight

/-! # Combining orbit ranks and signed induction by complex linearity -/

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
theorem sum_matrix (v : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points → ℂ)
    (l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points) :
    (∑ p ∈ middleSignatures b xs.sum, incidentFactor b xs (finrank ℂ V) *
      ∑ i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points,
        (rankUnit (passes b xs i.val p l.val) : ℂ) * v i) =
      (doubleFactor b : ℂ) * ∑ i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points,
        (inductionMap b.dual (kappa b xs.sum (finrank ℂ V)) (Finsupp.single i.val 1) l.val : ℂ) *
          v i := by
  rw [← Finset.mul_sum,Finset.sum_comm,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_mul,← mul_assoc,route_coefficient hc hR hG hp hn he hz i l,mul_assoc]

include hc hR hG hp hn he hz in
theorem weak_of_ranks (hs : AC.ClassicalCover s) (hu : AC.ClassicalCover r)
    (x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V)))
    (y : Signs → GroupOf (dualCover r) (doubledOrbit b xs (finrank ℂ V)))
    (h : ∀ p ∈ middleSignatures b xs.sum, ∀ l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points,
      orbitRank (dualCover r) l (y p) = incidentFactor b xs (finrank ℂ V) *
        ∑ i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points,
          (rankUnit (passes b xs i.val p l.val) : ℂ) * orbitRank s i x) :
    (∑ p ∈ middleSignatures b xs.sum, fullWeak (dualCover r) _ (y p)) =
      doubleFactor b •
        (inductionMap b.dual (kappa b xs.sum (finrank ℂ V))).baseChange ℂ (fullWeak s _ x) := by
  rw [induced_expansion hc hR hG hp hn he hz hs x,← Int.cast_smul_eq_zsmul ℂ,
    Finset.smul_sum]
  simp_rw [fullWeak_expansion (dual_classical hu)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_smul,smul_smul]
  refine congrArg (fun a : ℂ ↦ a • weakAtom l.val) ?_
  exact (Finset.sum_congr rfl (fun p hp ↦ h p hp l)).trans
    (sum_matrix hc hR hG hp hn he hz (fun i ↦ orbitRank s i x) l)

end BMSZ.Homogeneous
