import CombUnipotent.Theory.WavefrontHistorySource
import CombUnipotent.Theory.WavefrontInputs

/-! # The target comparison left by the matrix bound and the Appendix -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)

/-- Use the good filtration furnished by the support theorem.
The real target coefficient is an independent datum. -/
def onMatrix (hm : MatrixSupport Z u ρ) (n : real_target u) : Pair Z u π ρ :=
  fromSource Z u ha n hm.choose hm.choose_spec.1

/-- The target comparison does not use the preceding representation
or its filtration. Only the actual target action and cycle enter. -/
def TargetComparison (hm : MatrixSupport Z u ρ) (n : real_target u) : Prop := by
  have := Polarized.graded_noetherian hm.choose_spec.1
  let h := row_type (F := Z.family) (k := k)
  exact (point _ h (target_labels u) hm.choose.Gr n).SchmidVilonen h

variable [T2Space X] [ContinuousSMul ℂ X]
  (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  [SeparatingDual ℂ Y] (hm : MatrixSupport Z u ρ) (n : real_target u)

omit [SeparatingDual ℂ Y] in
include hv in
theorem onMatrix_sv (t : TargetComparison Z u hm n) :
    (model Z u (onMatrix Z u ha hm n)).SchmidVilonen :=
  ⟨source_comparison Z u ha hv _ rfl,t⟩

variable (h : Setup s xs q)
  (w : Expansion (flag u) (DualPart.momentDescent xs (q.1+q.2)))
  (hs : source_classes u v = top (flag u) w) (ht : Appendix (flag u) w n)

omit [T2Space X] [ContinuousSMul ℂ X] in
include hs ht h in
theorem onMatrix_induction :
    (model Z u (onMatrix Z u ha hm n)).Barbasch :=
  actual_barbasch Z u _ h w hs ht hm

/-- Target Schmid--Vilonen, the matrix inclusion and the top coefficient
identity suffice for the comparison of the two actual weak cycles. -/
def onMatrix_cycles (t : TargetComparison Z u hm n) : Weak.RealCycles Z u π ρ :=
  of_matrix Z u (onMatrix Z u ha hm n) h w hs ht ha hm (onMatrix_sv Z u ha hv hm n t)

end WavefrontRow
end BMSZ.Theory
