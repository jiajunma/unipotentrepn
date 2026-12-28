import CombUnipotent.Theory.WavefrontGermTrivial

/-! # Closedness of the full Levi from the three block equations -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open ClassicalGroup ClassicalGroup.Family Diagonal.Forms
open Analysis.RootDensity Analysis.Positive GoodIntegral.Directional
open MeasureTheory Filter Topology
open scoped Classical ContDiff ComplexConjugate

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
  locally σfinite inv NativePlane.locally_small NativePlane.locally_large

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {k : Cases s xs}
  (u : F.Coordinates k)

theorem levi_isClosed : IsClosed (Levi u : Set U.G) := by
  let W := u.frame.native.W
  let B := NativeCoordinates.action u.second.e
  let T : Set u.second.Y := LinearMap.range W.dual
  let S : Set u.second.Y := LinearMap.range W.j.toLinearMap
  have e : (Levi u : Set U.G) = (u.frame.native.par.P : Set U.G) ∩
      ((⋂ x, {g | B g (W.j x) ∈ S}) ∩
       ⋂ z, {g | B g (W.dual z) ∈ T}) := by
    ext g
    change g ∈ Levi u ↔ _
    rw [blocks_iff]
    constructor
    · rintro ⟨hg,hj,hd⟩
      refine ⟨hg,Set.mem_iInter.mpr ?_,Set.mem_iInter.mpr ?_⟩
      · intro x
        obtain ⟨w,hw⟩ := hj x
        exact ⟨w,hw.symm⟩
      intro z
      obtain ⟨w,hw⟩ := hd z
      exact ⟨w,hw.symm⟩
    rintro ⟨hg,hj,hd⟩
    refine ⟨hg,fun x ↦ ?_,fun z ↦ ?_⟩
    · obtain ⟨w,hw⟩ := Set.mem_iInter.mp hj x
      exact ⟨w,hw.symm⟩
    obtain ⟨w,hw⟩ := Set.mem_iInter.mp hd z
    exact ⟨w,hw.symm⟩
  have hT : IsClosed T := (LinearMap.range W.dual).isClosed_of_finiteDimensional
  have hS : IsClosed S := (LinearMap.range W.j.toLinearMap).isClosed_of_finiteDimensional
  have hB : Continuous B := u.C₂.cont
  rw [e]
  exact (flag_closed u).inter
    ((isClosed_iInter fun _ ↦ hS.preimage (hB.clm_apply continuous_const)).inter
      (isClosed_iInter fun _ ↦ hT.preimage (hB.clm_apply continuous_const)))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
