import CombUnipotent.Theory.WavefrontActual

/-! # Using the registered support and wavefront laws separately -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

section
variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
variable {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  (p : Pair Z u π ρ)
  (h : Setup s xs q)
  (w : Expansion (flag u) (DualPart.momentDescent xs (q.1+q.2)))
  (hs : p.source = top (flag u) w)
  (ht : Appendix (flag u) w p.target)
  {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  {D : LocalData} [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (reg : model Z u p ∈ D.parabolics)

omit hInducedSupport in
include ha reg h hs ht in
theorem same_cycles [SeparatingDual ℂ Y] (hm : MatrixSupport Z u ρ) :
    of_matrix Z u p h w hs ht ha hm (hSchmidVilonen.out _ reg) =
      realCycles Z u p reg ha h := rfl

end

variable {A R : InductionStep.ClassicalGroup} {S : Stage} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A S.toClassicalGroup R s xs q i)
  (u : Z.family.Coordinates k) {D : LocalData} [hInducedSupport : Fact (LocalData.InducedSupportOn D)]
  [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]
  (r : InductionFrame S) (hr : r ∈ D.inductionFrames S)
  (hp : r.P = u.split.flag)
  (hl : r.linear = [finrank ℂ u.split.flag])
  (hm : r.smaller = DualPart.momentDescent xs (q.1+q.2))
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [IsTopologicalAddGroup Y] [PolynormableSpace ℂ Y] [T2Space Y]
  {π : A.G →* (X →L[ℂ] X)} {ρ : S.G →* (Y →L[ℂ] Y)}
  (p : Pair Z u π ρ) (reg : model Z u p ∈ D.parabolics)
  (h : Setup s xs q) {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  (hc : @CompleteSpace r.X.E (IsTopologicalAddGroup.rightUniformSpace _))
  (e : r.X.E →L[ℂ] Y) (he : Function.Surjective e)
  (hv : ∀ g b, e (r.X.π g b) = ρ g (e b))

/-- Only the coefficient part of the registered wavefront formula is
queried. The graded bound is read from the registered induction frame. -/
def of_frame : Weak.RealCycles Z u π ρ := by
  haveI : SeparatingDual ℂ Y := Moment.separating
  have hf := matrix_on_sections Z u r hr hp hl hm hc e he hv
  exact of_split Z u p h ha (hSchmidVilonen.out _ reg)
    (actual_bound Z u p h hf)
    ((comparisons_iff _).mp (hWavefrontInduction.out _ reg)).2

theorem frame_cycles :
    of_frame Z u r hr hp hl hm p reg h ha hc e he hv = realCycles Z u p reg ha h := rfl

end WavefrontRow
end BMSZ.Theory
