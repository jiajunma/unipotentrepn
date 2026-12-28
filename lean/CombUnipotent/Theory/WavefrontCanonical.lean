import CombUnipotent.Theory.WavefrontReadPoint

/-! # The canonical real cycles of a filtered model -/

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
  (v : ILS.MarkedCycle)

/-- The target on real orbits is computed entirely from the preceding
class and the actual open-cell flag. -/
def outputCycle : real_target u :=
  (flag u).orbitMap s.dual (DualPart.momentDescent xs (q.1+q.2)) (source_classes u v)

variable {L : Layers A.V X} {M : Layers U.V Y}
  (f : Layers.Good (A.native.paths (Z.phase k).source.finite) A.native.K.subtype π L)
  (g : Layers.Good (U.native.paths (Z.phase i).target.finite) U.native.K.subtype ρ M)
  (h : Setup s xs q)
  (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)

def canonical : Pair Z u π ρ where
  source := source_classes u v
  target := outputCycle Z u v
  L := L
  M := M
  left := f
  right := g

include h hv in
theorem output_eq :
    RealClasses.encode (outputCycle Z u v) = InducedWeak s xs q v := by
  obtain ⟨a,ha,he⟩ := supported_sum u h (source_classes u v)
  rw [outputCycle,he]
  exact transfer_at u h hv (source_encoding u hv) ha

include h hv in
/-- The two comparisons on the canonical real cycles follow from the
two graded readings. Neither reading is taken from this new model. -/
theorem canonical_comparisons
    (a : (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2))).reads L.Gr (MYD.forget v))
    (b : (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))).reads M.Gr (InducedWeak s xs q v)) :
    let J := model Z u (canonical Z u v f g)
    J.SchmidVilonen ∧ J.Barbasch := by
  have := Polarized.graded_noetherian f
  have := Polarized.graded_noetherian g
  have ht := row_type (F := Z.family) (k := k)
  have hb := read_bounded (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) M.Gr b
  refine ⟨⟨?_,?_⟩,fun _ _ ↦ ⟨hb,?_⟩⟩
  · apply point_of_reads (orbitRanks A.space (DualPart.momentDescent xs (q.1+q.2)))
      ((flag u).adapted.row ht) (source_labels u) L.Gr (source_classes u v)
    rwa [source_encoding u hv]
  · apply point_of_reads (orbitRanks U.space (doubledOrbit s xs (q.1+q.2)))
      ht (target_labels u) M.Gr (outputCycle Z u v)
    rwa [output_eq Z u v h hv]
  · intro F hF
    obtain ⟨hk,hc⟩ := ranges u h
    have he := ((flag u).geometric_rule_iff ht hk hc).mp hF
    exact congrArg (fun t ↦ t (source_classes u v)) he.symm

end WavefrontRow
end BMSZ.Theory
