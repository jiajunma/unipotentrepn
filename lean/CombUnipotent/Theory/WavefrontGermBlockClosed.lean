import CombUnipotent.Theory.WavefrontGermSectionTrace

/-! # Matrix closedness of the two-block stabilizer -/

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

theorem flag_closed : IsClosed (u.frame.native.par.P : Set U.G) := by
  let W := u.frame.native.W
  let B := NativeCoordinates.action u.second.e
  let T : Set u.second.Y := LinearMap.range W.l.toLinearMap
  have e : (u.frame.native.par.P : Set U.G) =
      ⋂ z, {g | B g (W.l z) ∈ T} := by
    ext g
    change W.Stable g ↔ _
    constructor
    · intro h
      exact Set.mem_iInter.mpr fun z ↦ by
        obtain ⟨y,hy⟩ := h z
        exact ⟨y,hy.symm⟩
    intro h z
    obtain ⟨y,hy⟩ := Set.mem_iInter.mp h z
    exact ⟨y,hy.symm⟩
  have hT : IsClosed T := (LinearMap.range W.l.toLinearMap).isClosed_of_finiteDimensional
  have hB : Continuous B := u.C₂.cont
  rw [e]
  exact isClosed_iInter fun _ ↦ hT.preimage (hB.clm_apply continuous_const)

theorem block_closed : IsClosed (u.frame.native.W.levi : Set U.G) := by
  let W := u.frame.native.W
  let B := NativeCoordinates.action u.second.e
  let T : Set u.second.Y := LinearMap.range W.dual
  have e : (W.levi : Set U.G) = (u.frame.native.par.P : Set U.G) ∩
      ((⋂ x, {g | B g (W.j x) = W.j x}) ∩
       ⋂ z, {g | B g (W.dual z) ∈ T}) := by
    ext g
    constructor
    · rintro ⟨hg,hj,hd⟩
      refine ⟨hg,Set.mem_iInter.mpr hj,Set.mem_iInter.mpr ?_⟩
      intro z
      obtain ⟨w,hw⟩ := hd z
      exact ⟨w,hw.symm⟩
    rintro ⟨hg,hj,hd⟩
    refine ⟨hg,Set.mem_iInter.mp hj,fun z ↦ ?_⟩
    obtain ⟨w,hw⟩ := Set.mem_iInter.mp hd z
    exact ⟨w,hw.symm⟩
  have hT : IsClosed T := (LinearMap.range W.dual).isClosed_of_finiteDimensional
  have hB : Continuous B := u.C₂.cont
  rw [e]
  exact (flag_closed u).inter
    ((isClosed_iInter fun _ ↦ isClosed_eq (hB.clm_apply continuous_const) continuous_const).inter
      (isClosed_iInter fun _ ↦ hT.preimage (hB.clm_apply continuous_const)))

end BMSZ.Theory.WavefrontRow.Incidence.Germs
