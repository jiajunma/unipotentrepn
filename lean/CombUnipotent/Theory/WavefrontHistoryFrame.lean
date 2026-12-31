import CombUnipotent.Theory.WavefrontHistoryRegistration

/-! # The classical support theorem supplies the filtration of the induced sections -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {A R : InductionStep.ClassicalGroup} {S : Stage} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A S.toClassicalGroup R s xs q i)
  (u : Z.family.Coordinates k) {D : LocalData} [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  (r : InductionFrame S) (hr : r ∈ D.inductionFrames S)
  (hp : r.P = u.split.flag)
  (hl : r.linear = [finrank ℂ u.split.flag])
  (hm : r.smaller = DualPart.momentDescent xs (q.1+q.2))
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [PolynormableSpace ℂ Y] [T2Space Y]
  {π : A.G →* (X →L[ℂ] X)} {ρ : S.G →* (Y →L[ℂ] Y)}
  {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  (hc : @CompleteSpace r.X.E (IsTopologicalAddGroup.rightUniformSpace _))
  (e : r.X.E →L[ℂ] Y) (he : Function.Surjective e)
  (hv : ∀ g b, e (r.X.π g b) = ρ g (e b))

include hr hp hl hm he hv hc in
theorem TargetRegistration.of_frame
    (reg : ∃ n : real_target u, model Z u (onMatrix Z u ha
      (matrix_on_sections Z u r hr hp hl hm hc e he hv) n) ∈ D.parabolics) :
    TargetRegistration Z u ha D ρ :=
  of_matrix Z u ha (matrix_on_sections Z u r hr hp hl hm hc e he hv) reg

end WavefrontRow
end BMSZ.Theory
