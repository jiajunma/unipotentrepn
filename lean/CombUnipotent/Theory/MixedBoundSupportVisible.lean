import CombUnipotent.Theory.MixedBoundSupportPolar

/-! # An open support point suffices for a nonzero marked associated cycle -/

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

variable {A : ClassicalGroup} (d : A.CoverData) {xs : DualPart} {v : MarkedCycle}
  {M : Type} [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  {π : A.G →* (M →L[ℂ] M)}

theorem marked_nonzero (h : (assignment d xs).has π v)
    (hm : ∀ F : Layers A.V M, Layers.Good (A.native.paths d.finite) A.native.K.subtype π F →
      ∃ x ∈ Weak.matrices (A := A) F, x ∈ A.space.p ∧ HasColumns x xs) :
    ∃ j ∈ (Cycle.orbitRanks A.space xs).points, 0 < forget v j := by
  obtain ⟨_,_,F,f,hf,rfl⟩ := h
  obtain ⟨x,hx,hp,hc⟩ := hm F f
  have hv : Cycle.Valid (shared A) (compact d.standard.line) xs f.compact := hf
  obtain ⟨_,_,_,_,a,_⟩ := Cycle.valid_iff.mp hv
  have h' := ((index A xs).forgets (shared_normal A)).reads (shared_covers d) hf
  have := f.good
  obtain ⟨j,hj,hs⟩ := representative_support a hx hp hc
  exact ⟨j,hj,(Cycle.orbitRanks A.space xs).positive h' hj hs⟩

end BMSZ.Theory.MixedBound
