import CombUnipotent.Homogeneous.DoubleRankApplied

/-! # Summing through different auxiliary vacua -/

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

/-- The weak contribution at one signature, expressed in the
common signed group independently of the choices of vacuum. -/
def signatureRanks (C : ClassicalSpace V) (R : ClassicalSpace U)
    (b : Analysis.Kind) (xs : DualPart) (z : SYD.Cycle) (p : Signs) :
    ℂ ⊗[ℤ] SYD.Cycle :=
  ∑ l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points,
    (incidentFactor b xs (finrank ℂ V) *
      ∑ i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points,
        (rankUnit (passes b xs i.val p l.val) : ℂ) * (z i.val : ℂ)) • weakAtom l.val

include hG hp in
theorem signature_read {p : Signs} {T : DoubleMap s r b xs}
    (hT : DoubleGeometric hs hu b xs p T)
    {x : GroupOf s (DualPart.momentDescent xs (finrank ℂ V))}
    (hx : x ∈ matchingSector hs _) {z : SYD.Cycle}
    (hrank : ∀ i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points,
      orbitRank s i x = (z i.val : ℂ)) :
    fullWeak (dualCover r) _ (T (testedSource b hs _ x)) =
      signatureRanks C R b xs z p := by
  rw [fullWeak_expansion (dual_classical hu)]
  simp only [signatureRanks,DoubleGeometric.rank hG hp hs hu hT hx,hrank]

variable {X : Type} [AddCommGroup X] [Module (Analysis.SectionTen.Moment.Poly V) X]
  [Module ℂ X] [IsScalarTower ℂ (Analysis.SectionTen.Moment.Poly V) X]
  {K' : Type*} {ρ : K' → G} {w : K' → X →+ X}

omit [FiniteDimensional ℂ U] in
theorem orbitRank_associated (hρ : Covers s ρ) (hv : Cycle.Valid s ρ ys w)
    {z : SYD.Cycle} (h : (orbitRanks C ys).reads X z) (i : (orbitRanks C ys).points) :
    orbitRank s i (associatedClass hs hρ ys w) = (z i.val : ℂ) := by
  rw [associatedClass,orbitRank_extend,← Stabilizer.SquareRoot.reads_unique _
    (Stabilizer.canonical_reads hρ hv) h,Stabilizer.weak,LinearMap.comp_apply,
    Finsupp.lmapDomain_apply,Finsupp.mapDomain_apply_of_injective Subtype.val_injective]

include hc hR hG hp hn he hz hs in
theorem signature_sum
    (hρ : Covers s ρ) (hv : Cycle.Valid s ρ (DualPart.momentDescent xs (finrank ℂ V)) w)
    {z : SYD.Cycle} (h : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).reads X z) :
    (∑ p ∈ middleSignatures b xs.sum, signatureRanks C R b xs z p) =
      doubleFactor b • ((1 : ℂ) ⊗ₜ[ℤ] inductionMap b.dual (kappa b xs.sum (finrank ℂ V)) z) := by
  have e := induced_expansion hc hR hG hp hn he hz hs
    (associatedClass hs hρ (DualPart.momentDescent xs (finrank ℂ V)) w)
  rw [fullWeak_associated hs hρ hv h,LinearMap.baseChange_tmul] at e
  simp only [orbitRank_associated hs hρ hv h] at e
  rw [e,← Int.cast_smul_eq_zsmul ℂ,Finset.smul_sum]
  unfold signatureRanks
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_smul,smul_smul,
    sum_matrix hc hR hG hp hn he hz (fun i ↦ (z i.val : ℂ)) l]

end BMSZ.Homogeneous
