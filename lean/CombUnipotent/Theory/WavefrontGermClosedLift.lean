import CombUnipotent.Theory.WavefrontGermBaire

/-! # The unipotent radical in a finite central cover is closed -/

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

theorem closed_lift {G T : Type} [Group G] [Monoid T] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {B : G →* T} {H : Subgroup G} (h : RadicalCover.Data B H)
    (hc : IsClosed (H : Set G)) : IsClosed (RadicalCover.lift h : Set G) := by
  let N := RadicalCover.lift h
  let : LocallyCompactSpace H := hc.locallyCompactSpace
  let : SecondCountableTopology H :=
    inferInstanceAs (SecondCountableTopology (H : Set G))
  obtain ⟨z,hz⟩ := h.small
  let a : H := if h : z ∈ H then ⟨z,h⟩ else 1
  let b : Bool → H := fun i ↦ if i then a else 1
  have hN : IsClosed (N.subgroupOf H : Set H) := by
    apply closed_squares (N.subgroupOf H) (fun y ↦ ⟨y.val,y.prop,rfl⟩) b
    intro x
    obtain ⟨t,w,ht,hw,e⟩ := RadicalCover.image h x.val x.prop
    obtain ⟨y,hy,rfl⟩ := hw
    rcases hz t ht with ht₀ | ht₀
    · subst t
      exact ⟨false,⟨y,hy⟩,Subtype.ext e⟩
    subst t
    have ht' : z ∈ H := by
      simpa only [mul_inv_cancel_right] using H.mul_mem (show z*(y*y) ∈ H from e ▸ x.prop)
        (H.inv_mem (H.mul_mem hy hy))
    refine ⟨true,⟨y,hy⟩,Subtype.ext ?_⟩
    simpa [b,a,ht'] using e
  have e : (Subtype.val : H → G) '' (N.subgroupOf H : Set H) = (N : Set G) := by
    ext x
    exact ⟨by rintro ⟨y,h,rfl⟩; exact h,fun hx ↦ ⟨⟨x,RadicalCover.lower h hx⟩,hx,rfl⟩⟩
  change IsClosed (N : Set G)
  rw [← e]
  exact hc.isClosedEmbedding_subtypeVal.isClosedMap _ hN

end BMSZ.Theory.WavefrontRow.Incidence.Germs
