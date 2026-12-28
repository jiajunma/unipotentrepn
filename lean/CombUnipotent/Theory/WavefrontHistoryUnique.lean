import CombUnipotent.Theory.WavefrontHistorySource

/-! # Uniqueness of the real cycle on a bounded graded module -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

section
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] {C : ClassicalSpace W} {s : Kind} {xs ys : DualPart}
  (O : OrbitRanks V ys) (hs : RowType C s 0)
  (h : ∀ j, j ∈ O.points ↔ j ∈ SignedAt s xs C.gradingSignature)
  (E : Type) [AddCommGroup E] [Module (Poly V) E] [Module ℂ E]
  [IsScalarTower ℂ (Poly V) E] [IsNoetherian (Poly V) E]

variable {m n : OrbitCycle C xs}

theorem point_unique (b : bounded O E)
    (v : (point O hs h E m).SchmidVilonen hs)
    (w : (point O hs h E n).SchmidVilonen hs) : m = n := by
  have hv := (point O hs h E m).compare hs v (x := ()) b
  have hw := (point O hs h E n).compare hs w (x := ()) b
  apply RealClasses.encode_injective
  rw [← diagrams_cycles hs,← diagrams_cycles hs]
  exact congrArg (diagrams hs) (hv.trans hw.symm)

end

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  [T2Space X] [ContinuousSMul ℂ X]
  (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)

include ha hv in
theorem source_comparison_iff (p : Pair Z u π ρ) :
    (model Z u p).source.SchmidVilonen
      ((flag u).adapted.row (row_type (F := Z.family) (k := k))) ↔
    p.source = source_classes u v := by
  refine ⟨fun sv ↦ ?_,source_comparison Z u ha hv p⟩
  let t := {p with source := source_classes u v}
  have := Polarized.graded_noetherian p.left
  exact point_unique _ _ (source_labels u) p.L.Gr (source_bounded Z u p ha)
    sv (source_comparison Z u ha hv t rfl)

end WavefrontRow
end BMSZ.Theory
