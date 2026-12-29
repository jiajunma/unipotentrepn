import CombUnipotent.LeviExtension.UniformReading

/-! # The weak class of a quotient on compact finite vectors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Moment.Cycle.Stabilizer.FamilyBounds OrbitFibre

variable {U : ClassicalGroup} (d : U.CoverData) (xs : DualPart)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] [UniformSpace Y] [IsUniformAddGroup Y]
  [PolynormableSpace ℂ Y] [CompleteSpace Y] [T2Space Y] [FirstCountableTopology Y]
  {r : U.G →* (Y →L[ℂ] Y)} {a : SYD.Cycle}

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {t : U.G → X →L[ℂ] X} {p : X →L[ℂ] Y}

/-- On a genuine smooth model the rank reading is the weak
class of the actual action. -/
theorem weak_of_finite
    (h : (Weak.actual d xs).has t a) (b : Differential (U.native.paths d.finite) r)
    (hg : InductionStep.Genuine U.native.defining r)
    (hs : ∀ y, Continuous fun g ↦ r g y)
    (he : ∀ g x, p (t g x) = r g (p x))
    (hfin : ∀ y, FiniteOrbit U.native.K.subtype r y →
      ∃ x, FiniteOrbit U.native.K.subtype t x ∧ p x = y) :
    ∃ z, (Weak.actual d xs).has r z := by
  have : SeparatingDual ℂ Y := Moment.separating
  have ha : ranked d xs t a := by
    obtain ⟨π,v,rfl,hv,rfl⟩ := h
    exact ranks d hv
  obtain ⟨z,hz⟩ := ranked_of_finite d xs (t := t) (p := p) (a := a) (r := r)
    ha b he hfin
  exact ⟨z,(Weak.actual_iff_ranked d xs hg (Weak.adjoint d hs) hs).mpr hz⟩

end BMSZ.Theory.LeviExtension
