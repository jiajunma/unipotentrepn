import CombUnipotent.Homogeneous.DoubleRankIncidence

/-! # Signed induction on the actual orbit indices -/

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
  (i : (orbitRanks C (DualPart.momentDescent xs (finrank ℂ V))).points)

include hc hG hp in
theorem situation_at :
    ∃ E, point E = i.val ∧ sig E = C.gradingSignature ∧ (cols E).sum = finrank ℂ V ∧
      Situation b xs E := by
  obtain ⟨E,ht,hs,hf,ha⟩ := (indices_iff hc i.val).mp (orbitRanks_mem.mp i.prop)
  have hw := (hf.size (hG.descent hp).sorted).trans hG.descent_size
  exact ⟨E,ha,hs,hw,hp,ht,by rw [hw]; exact hG,by rw [hw]; exact hf⟩

include hc hR hG hp hn he hz in
theorem induced_supported {z : Point}
    (hnz : inductionMap b.dual (kappa b xs.sum (finrank ℂ V)) (Finsupp.single i.val 1) z ≠ 0) :
    z ∈ (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points := by
  obtain ⟨E,ha,hs,hw,h⟩ := situation_at hc hG hp i
  rw [← ha,← hw] at hnz
  obtain ⟨Z,ht,hq,hf,hz'⟩ := double_support h hn he hnz
  rw [hw] at hf hq
  rw [hs,← hz] at hq
  exact orbitRanks_mem.mpr ((indices_iff hR _).mpr ⟨Z,ht,hq,hf,hz'⟩)

include hc hR hG hp hn he hz in
/-- The matrix coefficient identity at the actual source and
doubled orbits. The scalar on the left counts the tests only
after their fibre contributions have been combined. -/
theorem route_coefficient (l : (orbitRanks R (doubledOrbit b xs (finrank ℂ V))).points) :
    incidentFactor b xs (finrank ℂ V) *
      ∑ p ∈ middleSignatures b xs.sum, (rankUnit (passes b xs i.val p l.val) : ℂ) =
        (doubleFactor b : ℂ) *
          (inductionMap b.dual (kappa b xs.sum (finrank ℂ V)) (Finsupp.single i.val 1) l.val : ℂ) := by
  obtain ⟨E,ha,hs,hw,h⟩ := situation_at hc hG hp i
  obtain ⟨Z,ht,hq,hf,hl⟩ := (indices_iff hR l.val).mp (orbitRanks_mem.mp l.prop)
  rw [← hw] at hf
  rw [hz,← hs,← hw] at hq
  have hv := signed_count h hn ht hf hq he
  have hv' := congrArg (Int.cast : ℤ → ℂ) hv
  rw [← inductionMap_basis,basis,ha,hl,hw] at hv'
  simp only [Int.cast_mul,Int.cast_sum,apply_ite (Int.cast : ℤ → ℂ),Int.cast_ofNat,
    Int.cast_one] at hv'
  simp only [incidentFactor,passes_iff ha hl]
  exact hv'

end BMSZ.Homogeneous
