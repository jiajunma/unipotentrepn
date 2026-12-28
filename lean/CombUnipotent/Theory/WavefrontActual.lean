import CombUnipotent.Theory.WavefrontSplit
import CombUnipotent.Theory.WavefrontRegistered

/-! # Independent inputs at the same normalized section action -/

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
variable {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  (p : Pair Z u π ρ)
  (h : Setup s xs q)
  (w : Expansion (flag u) (DualPart.momentDescent xs (q.1+q.2)))
  (hs : p.source = top (flag u) w)
  (ht : Appendix (flag u) w p.target)

include hs ht h in
theorem actual_equation : WavefrontEquation (model Z u p) :=
  equation_of_appendix _ (ranges u h).1 (middle_dimension u h)
    (ranges u h).2 (fun _ _ ↦ ⟨w,hs,ht⟩)

include h in
theorem actual_bound [SeparatingDual ℂ Y] (hm : MatrixSupport Z u ρ) :
    InductionBound (model Z u p) :=
  fun _ _ ↦ bounded_of_matrix Z u h hm p.right

include h hs ht in
/-- All the content of the combined local comparison can be supplied
by the matrix bound and Appendix A.3 in separate steps. -/
theorem actual_barbasch [SeparatingDual ℂ Y] (hm : MatrixSupport Z u ρ) :
    (model Z u p).Barbasch :=
  (comparisons_iff _).mpr ⟨actual_bound Z u p h hm,actual_equation Z u p h w hs ht⟩

variable {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)

/-- The chart needs precisely the two comparisons at this pair, with
the support assertion visible separately from all cycle identities. -/
def of_split (sv : (model Z u p).SchmidVilonen) (hb : InductionBound (model Z u p))
    (he : WavefrontEquation (model Z u p)) : Weak.RealCycles Z u π ρ := by
  have hm := source_bounded Z u p ha
  have hn := hb () hm
  refine Weak.RealCycles.of_comparison Z u p.source p.target
    ⟨p.L,p.left,hm,source_coefficients Z u p sv hm⟩
    ⟨p.M,p.right,hn,target_coefficients Z u p sv hn⟩ ?_
  obtain ⟨hk,hc⟩ := ranges u h
  have hT := row_type (F := Z.family) (k := k)
  have eq : p.target = (flag u).orbitMap s.dual (DualPart.momentDescent xs (q.1+q.2)) p.source :=
    he () hm _ (((flag u).geometric_rule_iff hT hk hc).mpr rfl)
  rw [eq]
  exact supported_sum u h p.source

/-- In particular, no support hypothesis about a theta lift on this
row is used when producing the actual two rank readings. -/
def of_matrix [SeparatingDual ℂ Y] (hm : MatrixSupport Z u ρ)
    (sv : (model Z u p).SchmidVilonen) : Weak.RealCycles Z u π ρ :=
  of_split Z u p h ha sv (actual_bound Z u p h hm)
    (actual_equation Z u p h w hs ht)

end WavefrontRow
end BMSZ.Theory
