import CombUnipotent.Theory.WavefrontSectionReadings
import CombUnipotent.Theory.WavefrontPairTransport
import CombUnipotent.Theory.WavefrontRegistered

/-! # Recovering the source filtration and real cycle from the previous row -/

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

/-- The preceding marked class already includes one good filtration.
No filtration of an induced representation is involved here. -/
def previousLayers : Layers A.V X :=
  Classical.choose ha.2.2

theorem previous_good : Layers.Good (A.native.paths (Z.phase k).source.finite)
    A.native.K.subtype π (previousLayers Z (k := k) ha) :=
  (Classical.choose_spec ha.2.2).choose

/-- The target cycle is left arbitrary. The source uses its computed
class on the adapted middle space and its actual good filtration. -/
def fromSource (n : real_target u) (M : Layers U.V Y)
    (g : Layers.Good (U.native.paths (Z.phase i).target.finite) U.native.K.subtype ρ M) :
    Pair Z u π ρ where
  source := source_classes u v
  target := n
  L := previousLayers Z (k := k) ha
  M := M
  left := previous_good Z (k := k) ha
  right := g

variable [T2Space X] [ContinuousSMul ℂ X]
  (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)

include ha hv in
/-- The pointwise Schmid--Vilonen equality on the source is a theorem
for every good filtration when the real cycle is read from the marked class. -/
theorem source_comparison (p : Pair Z u π ρ) (he : p.source = source_classes u v) :
    (model Z u p).source.SchmidVilonen
      ((flag u).adapted.row (row_type (F := Z.family) (k := k))) := by
  let a := (Z.phase k).source
  let O := orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))
  have h : O.reads p.L.Gr (MYD.forget v) :=
    ReadsAll.equiv a p.left (reads_all a (Weak.forgets a _ ha)) (ContinuousLinearEquiv.refl ℂ X)
      (fun _ _ ↦ rfl)
  have := Polarized.graded_noetherian p.left
  apply point_of_reads O _ (source_labels u) p.L.Gr p.source
  rwa [he,source_encoding u hv]

end WavefrontRow
end BMSZ.Theory
