import CombUnipotent.Homogeneous.DoubleRankAssembly
import CombUnipotent.Homogeneous.DoubleRankDouble

/-! # Proposition 10.5 in the complex group of all stabilizer modules -/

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

include hG hp in
theorem DoubleGeometric.rank {p : Signs} {L : DoubleMap s r b xs}
    (hL : DoubleGeometric hs hu b xs p L)
    {x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V))}
    (hx : x ∈ matchingSector hs _) (l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points) :
    orbitRank (dualCover r) l (L (testedSource b hs _ x)) =
      incidentFactor b xs (finrank ℂ V) *
        ∑ i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points,
          (rankUnit (passes b xs i.val p l.val) : ℂ) * orbitRank s i x := by
  obtain ⟨W,H,_,_,_,_,P,t,ht,D,M,hd,hb,hr,hw,rfl,hD,hM,rfl⟩ := hL
  rw [LinearMap.comp_apply,double_rank_at hd hb hr hG hp hw hs ht hu hD hM hx l,
    path_weight hd hb hr hG hp hw (fun i ↦ orbitRank s i x) l]

include hG in
theorem DoubleGeometric.opposite {p : Signs} {L : DoubleMap s r b xs}
    (hL : DoubleGeometric hs hu b xs p L)
    {x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V))}
    (hx : x ∈ oppositeSector hs _) :
    L x = 0 ∧ L (determinantClass hs _ x) = 0 := by
  obtain ⟨W,H,_,_,_,_,P,t,ht,D,M,hd,hb,_,_,_,hD,_,rfl⟩ := hL
  exact double_opposite hd hb hG hs ht hD hx

include hc hR hG hp hn he hz in
/-- The signed identity in Proposition 10.5 for every complex
linear combination in the matching central sector of (4.9).
The maps are the actual compositions through the real forms.
No positivity, simplicity or admissibility hypothesis is needed. -/
theorem double_weak (hT : ∀ p ∈ middleSignatures b xs.sum, DoubleGeometric hs hu b xs p (T p))
    {x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V))}
    (hx : x ∈ matchingSector hs _) :
    (∑ p ∈ middleSignatures b xs.sum, fullWeak (dualCover r) _ (T p (testedSource b hs _ x))) =
      doubleFactor b •
        (inductionMap b.dual (kappa b xs.sum (finrank ℂ V))).baseChange ℂ (fullWeak s _ x) :=
  weak_of_ranks hc hR hG hp hn he hz hs hu x (fun p ↦ T p (testedSource b hs _ x))
    (fun p h ↦ DoubleGeometric.rank hG hp hs hu (hT p h) hx)

end BMSZ.Homogeneous
