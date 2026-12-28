import CombUnipotent.Theory.MixedBoundSupportVisible

/-! # The two conclusions of Lemma 10.8 for an actual bounded smooth row -/

noncomputable section

namespace BMSZ.Theory.MixedBound
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.QuotientDual
open Analysis.SectionTen.Moment Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodParameter
open scoped Classical ComplexConjugate
open Orbit DualPart Counting Module
open ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open _root_.ILS Orbit.MYD

variable {S : Stage} (u : OrbitFrame S)
  {D : LocalData} [LocalAssumptions D] (P : Central.Parameters D S)
  (A : P.Action) (X : Smooth S)
  (d : S.toClassicalGroup.CoverData)
  (ho : DualOrbit S.rows (root S.sig.kind))
  (e : Estimates u P)
  (hc : @CompleteSpace X.E (IsTopologicalAddGroup.rightUniformSpace _))
  (ht : Nontrivial X.E)
  (hi : Analysis.Positive.Irreducible (fun g ↦ (X.π g).toLinearMap))
  (hz : Infinitesimal X.d S.center.incl (S.center.character S.rows))
  (hg : Genuine S.native.defining X.π)
  {v : MarkedCycle} (hv : (assignment d u.orbit).has X.π v)

include d ho e hc ht hi hz hg hv

theorem coefficient_pos :
    ∃ j ∈ u.ranks.points, 0 < forget v j :=
  marked_nonzero d hv fun F f ↦
    (consequences u P X d ho e hc ht hi hz hg ⟨v,hv⟩ F f).1

theorem nonzero : v ≠ 0 := by
  obtain ⟨j,_,hj⟩ := coefficient_pos u P X d ho e hc ht hi hz hg hv
  rintro rfl
  simp at hj

include A in
theorem lemma_10_8 :
    P.ideal ≤ Annihilator.ideal X.d ∧ v ≠ 0 :=
  ⟨bounded u P A X d ho e hc ht hi hz hg ⟨v,hv⟩,nonzero u P X d ho e hc ht hi hz hg hv⟩

include A in
theorem good_lemma_10_8
    (hp : OrbitInput S.rows (root S.sig.kind)) (he : S.ideal = P.left) :
    annihilator X.d = S.ideal ∧ v ≠ 0 := by
  obtain ⟨ha,hn⟩ := lemma_10_8 u P A X d ho e hc ht hi hz hg hv
  rw [GoodParameter.singular P hp] at ha
  rw [← Annihilator.coe,he,(Annihilator.maximal P.left_max).mp ha]
  exact ⟨rfl,hn⟩

end BMSZ.Theory.MixedBound
