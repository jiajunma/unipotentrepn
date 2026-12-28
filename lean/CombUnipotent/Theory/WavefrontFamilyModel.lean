import CombUnipotent.Theory.WavefrontFamilyCycles
import CombUnipotent.Theory.WavefrontHistoryInduced

/-! # Changing the Levi extension while keeping the source and flag fixed -/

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
  {ι : Type}

/-- The indices correspond to a selected family of Levi extensions.
The action, filtration and real character cycle on the ambient group
can vary with this index. The restricted real cycle is common. -/
structure InducedFamily (ι : Type) where
  Y : ι → ClassicalGroup.Sections U
  M : ∀ j, Layers U.V (Y j).X
  good : ∀ j, Layers.Good (U.native.paths (Z.phase i).target.finite)
    U.native.K.subtype (Y j).τ (M j)
  m : real_source u
  n : ι → real_target u

/-- At each parameter one can use the filtration from the support theorem. -/
def InducedFamily.of_matrix (Y : ι → ClassicalGroup.Sections U)
    (t : ∀ j, MatrixSupport Z u (Y j).τ) (m : real_source u)
    (n : ι → real_target u) : InducedFamily Z u ι where
  Y := Y
  M j := (t j).choose
  good j := (t j).choose_spec.1
  m := m
  n := n

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : A.G →* (X →L[ℂ] X)} {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  (d : InducedFamily Z u ι)

def InducedFamily.pair (j : ι) : Pair Z u π (d.Y j).τ :=
  { fromSource Z u ha (d.n j) (d.M j) (d.good j) with source := d.m }

def InducedFamily.target (j : ι) :
    CycleData U.space (induceComplex s.dual (finrank ℂ u.split.flag)
      (DualPart.momentDescent xs (q.1+q.2))) := by
  haveI := Polarized.graded_noetherian (d.good j)
  exact point _ (row_type (F := Z.family) (k := k)) (target_labels u) (d.M j).Gr (d.n j)

/-- There is one actual graded source and one graded target per
parameter. Neither the source nor the target character cycles are
specified by any induction or multiplicity formula in this definition. -/
def InducedFamily.parabolic : ParabolicModel := by
  haveI := Polarized.graded_noetherian (previous_good Z (k := k) ha)
  have ht := row_type (F := Z.family) (k := k)
  exact {
    V := U.V
    C := U.space
    s := s.dual
    hs := ht
    P := u.split.flag
    hp := flag u
    xs := DualPart.momentDescent xs (q.1+q.2)
    source := point _ ((flag u).adapted.row ht) (source_labels u)
      (previousLayers Z (k := k) ha).Gr d.m
    target := CycleData.family (d.target Z u)
    Levi := ι
    restriction _ := ()
    normalized j := ⟨j,()⟩ }

theorem InducedFamily.barbasch :
    (d.parabolic Z u ha).Barbasch ↔ ∀ j, (model Z u (d.pair Z u ha j)).Barbasch := by
  exact ⟨fun h j _ ↦ h j, fun h j ↦ h j ()⟩

theorem InducedFamily.at_index (j : ι)
    (sv : (d.parabolic Z u ha).SchmidVilonen) :
    (model Z u (d.pair Z u ha j)).SchmidVilonen := by
  exact ⟨sv.1,(CycleData.family_sv (d.target Z u)
    (row_type (F := Z.family) (k := k))).mp sv.2 j⟩

end WavefrontRow
end BMSZ.Theory
