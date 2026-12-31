import CombUnipotent.Theory.WavefrontHistoryInputs

/-! # The support input on a quotient of an actual parabolic action -/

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
  {Y : Type}
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [PolynormableSpace ℂ Y] [T2Space Y]
  {ρ : S.G →* (Y →L[ℂ] Y)}
  {v : ILS.MarkedCycle}
  (hc : @CompleteSpace r.X.E (IsTopologicalAddGroup.rightUniformSpace _))
  (e : r.X.E →L[ℂ] Y) (he : Function.Surjective e)
  (hv : ∀ g b, e (r.X.π g b) = ρ g (e b))

include hr hp hl hm he hv hc in
/-- The matrix estimate may be proved on a complete smooth realization.
The character comparisons belong to the quotient used in the row. -/
theorem TargetInputs.of_frame {n : real_target u} (t : TargetWitness Z u ρ n)
    (w : Expansion (flag u) (DualPart.momentDescent xs (q.1+q.2)))
    (hs : source_classes u v = top (flag u) w) (ht : Appendix (flag u) w n) :
    TargetInputs Z u v ρ :=
  ⟨matrix_on_sections Z u r hr hp hl hm hc e he hv,n,w,hs,t,ht⟩

end WavefrontRow
end BMSZ.Theory
