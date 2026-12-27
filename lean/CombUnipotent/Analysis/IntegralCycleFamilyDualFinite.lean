import CombUnipotent.Analysis.IntegralCycleFamilyBar
import CombUnipotent.Analysis.IntegralFockBaire

/-! # Compact admissibility of the conjugate preceding row -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.ClassicalSpace.PolarOrbit
open OrbitFibre OrbitFibre.Polarized BMSZ.Cayley.KS Graded _root_.ILS BMSZ.Orbit.MYD
open InductionStep BMSZ.ClassicalSpace.PolarOrbit.Infinitesimal
open MeasureTheory QuotientDual Symplectic PolynomialImage Heisenberg
open scoped Classical Fibres
attribute [local instance] ClassicalGroup.dk_compact ClassicalGroup.dk_count
  ClassicalGroup.dk_right ClassicalGroup.dk_inv ClassicalGroup.dk_finite ClassicalGroup.dk_open
  Two.model_poly CompletedTensor.polynormable polynormable_quotient
  CompletedTensor.first_countable first_quotient

namespace Bar

variable {A : Stage} (X : Smooth A)

/-- The conjugate action as a representation. -/
def rep : A.G →* (Bar X.E →L[ℂ] Bar X.E) where
  toFun := action X
  map_one' := by
    ext x
    change toBar (X.π 1 (ofBar x)) = x
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change toBar (X.π (g*h) (ofBar x)) = _
    rw [map_mul]
    rfl

/-- Conjugating the finite spans and their countable exhaustion uses
semilinear images. No decomposition of the compact representation is needed. -/
theorem countable (h : CountableTypes A.native.K.subtype X.π) :
    CountableTypes A.native.K.subtype (rep X) := by
  obtain ⟨U,hU,he⟩ := h
  refine ⟨fun n ↦ (U n).map toBar.toLinearMap,fun n ↦ ?_,fun x hx ↦ ?_⟩
  · exact Module.Finite.iff_fg.mpr
      ((Module.Finite.iff_fg.mp (hU n)).map toBar.toLinearMap)
  · have hf := (Module.Finite.iff_fg.mp hx).map ofBar.toLinearMap
    rw [Submodule.map_span, ← Set.range_comp] at hf
    obtain ⟨n,hn⟩ := he (ofBar x) (Module.Finite.iff_fg.mpr hf)
    exact ⟨n,ofBar x,hn,rfl⟩

variable {X}

theorem filtered {xs : DualPart} {t : MarkedCycle} {d : A.toClassicalGroup.CoverData}
    (ha : (assignment d xs).has X.π t) : CountableTypes A.native.K.subtype X.π := by
  obtain ⟨F,g,_⟩ := ha.2.2
  exact g.countableTypes

/-- Compact admissibility for the conjugate is a consequence of the good
filtration and completeness of the preceding row. -/
theorem admissible {xs : DualPart} {t : MarkedCycle} {d : A.toClassicalGroup.CoverData}
    (r : Result X) (ha : (assignment d xs).has X.π t) :
    Admissible A.dk A.native.K.subtype (action X) := by
  have hc : @CompleteSpace (Bar X.E) (IsTopologicalAddGroup.rightUniformSpace _) := r.complete
  have hm := (countable X (filtered (X := X) ha)).irreducible hc
  have hs (x : Bar X.E) : Continuous fun k ↦ rep X (A.native.K.subtype k)⁻¹ x :=
    toBar.continuous.comp ((X.strong (ofBar x)).comp continuous_subtypeVal.inv)
  exact InductionStep.admissible (t := rep X) (i := A.native.K.subtype) (dk := A.dk) hc hs hm

end Bar

end BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds
