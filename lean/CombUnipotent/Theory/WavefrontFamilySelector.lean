import CombUnipotent.Theory.WavefrontFamilyTransport

/-! # Selecting the induction frame used by one quotient -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

abbrev FrameLabel := Σ S : Stage, InductionFrame S

/-- There is no registration requirement on a single frame. The
singleton list only records which frame realizes the quotient. -/
def onlyFrame (q : FrameLabel) : LocalData where
  inductionFrames S := {r | (⟨S,r⟩ : FrameLabel) = q}

variable {D E : LocalData} {U : InductionStep.ClassicalGroup} {P : Submodule ℂ U.V}
  {ys : DualPart} {Y : ClassicalGroup.Sections U}

theorem FrameOn.mono (f : FrameOn D P ys Y)
    (t : ∀ S, D.inductionFrames S ⊆ E.inductionFrames S) : FrameOn E P ys Y := by
  cases f with
  | frame r hr hl hc N v hv he => exact .frame r (t _ hr) hl hc N v hv he

theorem FrameOn.select (f : FrameOn D P ys Y) :
    ∃ q : FrameLabel, FrameOn (onlyFrame q) P ys Y ∧ q.2 ∈ D.inductionFrames q.1 := by
  cases f with
  | frame r hr hl hc N v hv he =>
    exact ⟨⟨_,r⟩,.frame r rfl hl hc N v hv he,hr⟩

theorem FrameOn.use_selected {q : FrameLabel} (f : FrameOn (onlyFrame q) P ys Y)
    (t : q.2 ∈ D.inductionFrames q.1) : FrameOn D P ys Y := by
  apply f.mono
  intro S r h
  change (⟨S,r⟩ : FrameLabel) = q at h
  subst q
  exact t

end WavefrontRow
end BMSZ.Theory
