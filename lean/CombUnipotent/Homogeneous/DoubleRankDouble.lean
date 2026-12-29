import CombUnipotent.Homogeneous.DoubleRankFirst
import CombUnipotent.Homogeneous.DoubleRankSecond

/-! # The double geometric rank at one fixed intermediate signature -/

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

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [FiniteDimensional ℂ U]
  (hd : P.IsHoweDual C) (hb : Realizes P b) (hr : R.IsHoweDual P)
  (hG : Good b xs (finrank ℂ V)) (hp : Partition (Orbit.orthogonal b) xs)
  (hw : xs.sum = finrank ℂ W)
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t) (hu : AC.ClassicalCover r)
  {D : GroupOf s (DualPart.momentDescent xs (finrank ℂ V)) →ₗ[ℂ] GroupOf (dualCover t) xs}
  {M : GroupOf (dualCover t) xs →ₗ[ℂ] GroupOf (dualCover r) (doubledOrbit b xs (finrank ℂ V))}
  (hD : Geometric s t (DualPart.momentDescent xs (finrank ℂ V)) xs D hs ht)
  (hM : Geometric (dualCover t) r xs (doubledOrbit b xs (finrank ℂ V)) M (dual_classical ht) hu)

include hd hb hr hG hp hw hD hM in
/-- The exact contribution at a fixed doubled orbit from one
intermediate signature. Both determinant tests are included in
the symplectic and metaplectic rows. -/
theorem double_rank_at {x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V))}
    (hx : x ∈ matchingSector hs _) (l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points) :
    orbitRank (dualCover r) l (M (D (testedSource b hs _ x))) =
      incidentFactor b xs (finrank ℂ V) *
        ∑ j : (orbitRanks P xs).points with (AC.incident R P j l).Nonempty,
          ∑ i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points
            with (AC.incident P C i j).Nonempty, orbitRank s i x := by
  rw [second_rank_at s t r b xs hs ht hu hd hb hr hG hp hw D M hD hM,
    incidentRank,LinearMap.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(first_rank_at s t b xs hs ht hd hb hG D hD).1 x hx j,sourceRankAt,LinearMap.sum_apply]

include hd hb hG hD in
/-- On the other central sector the first image vanishes for
both inputs, so every second map gives zero separately. -/
theorem double_opposite {x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V))}
    (hx : x ∈ oppositeSector hs _) :
    M (D x) = 0 ∧ M (D (determinantClass hs _ x)) = 0 := by
  obtain ⟨h,h'⟩ := (first_rank_at s t b xs hs ht hd hb hG D hD).2 x hx
  rw [h,h',map_zero]
  exact ⟨rfl,rfl⟩

end BMSZ.Homogeneous
