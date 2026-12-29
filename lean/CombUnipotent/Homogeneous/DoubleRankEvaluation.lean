import CombUnipotent.Homogeneous.DoubleRankReflection
import CombUnipotent.Homogeneous.DoubleRankSource

/-! # Fibre evaluation in the first geometric lift on the complex group -/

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

open OrbitFibre Characters

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {A : AC.Generator s (DualPart.momentDescent xs (finrank ℂ V))}
  {j : (orbitRanks P xs).points} {f : W →ₗ[ℂ] V}
  {L : AC.KGroup s (DualPart.momentDescent xs (finrank ℂ V)) →+ AC.KGroup (dualCover t) xs}
  (hs : AC.ClassicalCover s) (ht : AC.ClassicalCover t)
  (hL : AC.OnGenerators L)

include hL in
theorem entry_at_incidence (hf : f ∈ AC.incident P C A.base j) :
    orbitRank (dualCover t) j (transferComplex hs ht L
      (AC.Bundles.extend hs _ (entryClass A))) =
        (finrank ℂ (A.space ⧸ AC.relations A f) : ℂ) := by
  rw [transfer_extend,orbitRank_extend]
  exact_mod_cast entry_quotient_rank hL hf

include hL in
theorem entry_off_incidence (he : ¬(AC.incident P C A.base j).Nonempty) :
    orbitRank (dualCover t) j (transferComplex hs ht L
      (AC.Bundles.extend hs _ (entryClass A))) = 0 := by
  rw [transfer_extend,orbitRank_extend]
  exact_mod_cast ranks_zero hL he

include hL in
theorem entry_opposite (ha : oppositeFibre A) :
    transferComplex hs ht L (AC.Bundles.extend hs _ (entryClass A)) = 0 := by
  rw [transfer_extend,opposite_entry hL ha,map_zero]

include hL in
/-- At zero excess each prescribed lift has the whole fibre.
At excess one there are two tests with complementary ranks. -/
theorem entry_tested (hd : P.IsHoweDual C) (hG : Good b xs (finrank ℂ V))
    (hg : GenuineFibre s (orbitRanks C _) A.base A.action)
    (j : (orbitRanks P xs).points) :
    orbitRank (dualCover t) j (transferComplex hs ht L
      (testedSource b hs _ (AC.Bundles.extend hs _ (entryClass A)))) =
        incidentFactor b xs (finrank ℂ V) *
          sourceRankAt s _ j (AC.Bundles.extend hs _ (entryClass A)) := by
  rw [source_rank_entry,testedSource,incidentFactor]
  by_cases he : (AC.incident P C A.base j).Nonempty
  · rw [ite_eq_left he]
    obtain ⟨f,hf⟩ := he
    have hi := incident_data hd hG.1 hf
    by_cases hn : finrank ℂ V = xs.tail.sum
    · by_cases hc : b = .C ∨ b = .M
      · rw [ite_eq_left hc,ite_eq_left ⟨hc,hn⟩,LinearMap.add_apply,LinearMap.id_apply,
          determinantClass_entry,map_add,map_add,entry_at_incidence hs ht hL hf,
          entry_at_incidence hs ht hL (A := determinantEntry A) hf,
          kernel_naive_rank t hs hg hi hf hn,
          kernel_naive_rank t hs (determinant_genuine hg) hi hf hn,two_mul]
        rfl
      rw [ite_eq_right hc,ite_eq_right (fun h ↦ hc h.1),LinearMap.id_apply,
        entry_at_incidence hs ht hL hf,kernel_naive_rank t hs hg hi hf hn,one_mul]
    rw [ite_eq_left (good_defect hG hn),ite_eq_right (fun h ↦ hn h.2),LinearMap.add_apply,
      LinearMap.id_apply,determinantClass_entry,map_add,map_add,entry_at_incidence hs ht hL hf,
      entry_at_incidence hs ht hL (A := determinantEntry A) hf,one_mul]
    exact_mod_cast kernel_pair_rank t hs hg hi hf hG hn
  rw [ite_eq_right he,mul_zero]
  split
  · rw [LinearMap.add_apply,LinearMap.id_apply,determinantClass_entry,map_add,map_add,
      entry_off_incidence hs ht hL he,entry_off_incidence hs ht hL (A := determinantEntry A) he,
      add_zero]
  rw [LinearMap.id_apply,entry_off_incidence hs ht hL he]

end BMSZ.Homogeneous
