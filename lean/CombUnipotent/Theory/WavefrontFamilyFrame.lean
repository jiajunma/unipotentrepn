import CombUnipotent.Theory.WavefrontFamilyLocal

/-! # Using a registered induction frame on the actual section action -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

/-- A smooth model with the same group, flag and residual orbit
gives a quotient realization of these sections. The linear block
has trivial nilpotent orbit. The registered theorem provides the
matrix calculation separately. -/
inductive FrameOn (D : LocalData) :
    {U : InductionStep.ClassicalGroup} → Submodule ℂ U.V → DualPart →
      ClassicalGroup.Sections U → Prop where
  | frame {S : Stage} (r : InductionFrame S) (hr : r ∈ D.inductionFrames S)
      (hl : r.linear = [finrank ℂ r.P])
      (hc : @CompleteSpace r.X.E (IsTopologicalAddGroup.rightUniformSpace _))
      (Y : ClassicalGroup.Sections S.toClassicalGroup)
      (e : r.X.E →L[ℂ] Y.X) (he : Function.Surjective e)
      (hv : ∀ g b, e (r.X.π g b) = Y.τ g (e b)) :
      FrameOn D (U := S.toClassicalGroup) r.P r.smaller Y

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {D : LocalData} [hInducedSupport : Fact (LocalData.InducedSupportOn D)] {Y : ClassicalGroup.Sections U}

theorem FrameOn.matrix
    (r : FrameOn D u.split.flag (DualPart.momentDescent xs (q.1+q.2)) Y) :
    MatrixSupport Z u Y.τ := by
  generalize hp : u.split.flag = P at r
  generalize hs : DualPart.momentDescent xs (q.1+q.2) = ys at r
  cases r with
  | frame r hr hl hc N e he hv =>
    exact matrix_on_sections Z u r hr hp.symm
      (by rw [hp]
          exact hl) hs.symm hc e he hv

end WavefrontRow
end BMSZ.Theory
