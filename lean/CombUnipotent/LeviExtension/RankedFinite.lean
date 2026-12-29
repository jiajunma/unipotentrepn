import CombUnipotent.LeviExtension.ImageCutoff
import CombUnipotent.LeviExtension.FiniteImage
import CombUnipotent.Analysis.IntegralCycleFamilyRecognitionActual

/-! # Transporting the orbit bound on compact finite vectors -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.StarExact Analysis.QuotientDual
open Module Orbit Orbit.SYD Moment
open scoped Classical
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open Moment.Cycle.Stabilizer.FamilyBounds OrbitFibre

variable {U : ClassicalGroup} (d : U.CoverData) (xs : DualPart)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  {t : U.G → X →L[ℂ] X} {r : U.G →* (Y →L[ℂ] Y)}
  {p : X →L[ℂ] Y} {a : SYD.Cycle}

/-- Projecting onto the compact finite vectors of another action
gives an honest rank reading. This uses only differentiability of
the target and imposes no prior nilpotence assumption on it. -/
theorem ranked_of_finite [SeparatingDual ℂ Y]
    (h : ranked d xs t a) (D : Differential (U.native.paths d.finite) r)
    (he : ∀ g x, p (t g x) = r g (p x))
    (hfin : ∀ y, FiniteOrbit U.native.K.subtype r y →
      ∃ x, FiniteOrbit U.native.K.subtype t x ∧ p x = y) :
    ∃ b, ranked d xs r b := by
  obtain ⟨F,hf,hF⟩ := h
  obtain ⟨G,hg,q,hq⟩ := graded_onto_of_finite hf D he hfin
  have := Polarized.graded_noetherian hg
  obtain ⟨b,hb⟩ := reading_on_quotient _ hF q hq
  exact ⟨b,G,hg,hb⟩

end BMSZ.Theory.LeviExtension
