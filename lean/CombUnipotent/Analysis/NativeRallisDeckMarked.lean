import CombUnipotent.Analysis.NativeRallisDeckValidity
import CombUnipotent.Analysis.NativeRallisLength

/-! # A valid assignment forces the central sign on the smooth source -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open BMSZ.Analysis.SectionTen BMSZ.Analysis.SectionTen.InductionStep
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds
open Symplectic Symplectic.Two OpenCell OpenCell.Compact Filter Topology
open BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open QuotientDual StarExact.Decay BMSZ.Orbit.MYD _root_.ILS
open scoped Classical

attribute [local instance] dk_compact dk_count dk_right dk_finite dk_open dk_inv

variable {A : ClassicalGroup} (d : A.CoverData)
  {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : A.G →* (E →L[ℂ] E)}
  {xs : DualPart} {v : MarkedCycle}

theorem genuine_of_valid (c : CasselmanWallach d π) {F : Layers A.V E}
    (a : Layers.Good (A.native.paths d.finite) A.native.K.subtype (⇑π) F)
    (hv : Cycle.Valid (shared A) (compact d.standard.line) xs a.compact) :
    InductionStep.Genuine A.native.defining π := by
  intro hm g hg hn
  have := c.poly
  have := c.count
  have := c.separated
  let : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have := c.complete
  have hs (x : E) : Continuous fun k ↦ π (A.native.K.subtype k)⁻¹ x :=
    (c.strong x).comp continuous_subtypeVal.inv
  have ha := accepts_compact (dk := A.dk) (i := fun k ↦ (A.native.K.subtype k)⁻¹) hs
  have he := finite_dense hs ha
  let k : A.native.K := ⟨g,ker_compact hg⟩
  intro x
  refine closure_minimal (s := (finiteSpace A.native.K.subtype π : Set E))
    (t := {y | π g y = -y}) ?_ (isClosed_eq (π g).continuous continuous_id.neg) (he x)
  intro y hy
  exact finite_sign a k (square d hg) (graded_sign d a hv hm k hg hn) y hy

theorem genuine_of_class (c : CasselmanWallach d π) (h : (assignment d xs).has π v) :
    InductionStep.Genuine A.native.defining π := by
  obtain ⟨_,_,_,a,hv,_⟩ := h
  exact genuine_of_valid d (xs := xs) c a hv

theorem genuine_of_orbit (c : CasselmanWallach d π) (h : onOrbit d xs π v) :
    InductionStep.Genuine A.native.defining π := by
  obtain ⟨_,_,a,hv,_⟩ := h
  exact genuine_of_valid d c a hv

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
