import CombUnipotent.Theory.WavefrontFamilyLocal

/-! # Assembling a single parabolic comparison from the registered points -/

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

variable {X : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  {π : A.G →* (X →L[ℂ] X)} {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  (d : InducedFamily Z u ι)

/-- If the index set is nonempty, the common source comparison
is present in at least one member of the family. -/
theorem InducedFamily.sv_iff [Nonempty ι] :
    (d.parabolic Z u ha).SchmidVilonen ↔
      ∀ j, (model Z u (d.pair Z u ha j)).SchmidVilonen := by
  constructor
  · exact fun h j ↦ d.at_index Z u ha j h
  · intro h
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact ⟨(h j).1,(CycleData.family_sv (d.target Z u)
      (row_type (F := Z.family) (k := k))).mpr (fun i ↦ (h i).2)⟩

theorem InducedFamily.comparisons_iff [Nonempty ι] :
    ((d.parabolic Z u ha).SchmidVilonen ∧ (d.parabolic Z u ha).Barbasch) ↔
      ∀ j, (model Z u (d.pair Z u ha j)).SchmidVilonen ∧
        (model Z u (d.pair Z u ha j)).Barbasch := by
  rw [d.sv_iff Z u ha,d.barbasch Z u ha,forall_and]

variable {D : LocalData} (Y : ι → ClassicalGroup.Sections U)

/-- Each point supplies its own target filtration and real cycle.
The restricted action and its filtration are already the same. -/
theorem InducedFamily.assemble (r : ∀ j, TargetRegistration Z u ha D (Y j).τ) :
    ∃ d : InducedFamily Z u ι, d.Y = Y ∧ d.m = source_classes u v ∧
      ∀ j, model Z u (d.pair Z u ha j) ∈ D.parabolics := by
  unfold TargetRegistration at r
  choose n M g h using r
  exact ⟨⟨Y,M,g,source_classes u v,n⟩,rfl,rfl,h⟩

/-- The family satisfies both comparisons without a closure
assumption on the list of parabolic registrations. -/
theorem InducedFamily.of_points [Nonempty ι] [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
    [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]
    (r : ∀ j, TargetRegistration Z u ha D (Y j).τ) :
    ∃ d : InducedFamily Z u ι, d.Y = Y ∧
      (d.parabolic Z u ha).SchmidVilonen ∧ (d.parabolic Z u ha).Barbasch := by
  obtain ⟨t,he,_,ht⟩ := InducedFamily.assemble Z u ha Y r
  exact ⟨t,he,(t.comparisons_iff Z u ha).mpr (fun j ↦ ParabolicModel.comparisons (ht j))⟩

end WavefrontRow
end BMSZ.Theory
