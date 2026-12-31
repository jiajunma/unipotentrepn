import CombUnipotent.Theory.WavefrontHistoryTarget
import CombUnipotent.Theory.WavefrontHistoryUnique

/-! # Normalizing a registered comparison without changing either real cycle -/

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

variable [T2Space X] [ContinuousSMul ℂ X]
    (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
    (p : Pair Z u π ρ)

/-- Normalize only the source model. An arbitrary target filtration
and the real target cycle of the original comparison are retained. -/
def atSource : Pair Z u π ρ :=
  fromSource Z u ha p.target p.M p.right

include hv in
theorem normalize_comparisons (he : p.source = source_classes u v)
    (sv : (model Z u p).target.SchmidVilonen (model Z u p).hs)
    (hi : (model Z u p).Barbasch) :
    (model Z u (atSource Z u ha p)).SchmidVilonen ∧
      (model Z u (atSource Z u ha p)).Barbasch := by
  refine ⟨⟨source_comparison Z u ha hv _ rfl,sv⟩,fun _ _ ↦ ?_⟩
  obtain ⟨b,h⟩ := hi () (source_bounded Z u p ha)
  refine ⟨b,fun F hf ↦ ?_⟩
  change p.target = F (source_classes u v)
  rw [← he]
  exact h F hf

variable {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)]

include hv in
/-- Existing registrations imply the comparison on the filtration
chosen from the strict predecessor. No closure property of the list of
registered models under a filtration change is needed. -/
theorem registered_atSource (reg : model Z u p ∈ D.parabolics) :
    (atSource Z u ha p).source = p.source ∧
    (atSource Z u ha p).target = p.target ∧
    (model Z u (atSource Z u ha p)).SchmidVilonen ∧
    (model Z u (atSource Z u ha p)).Barbasch := by
  have he := (source_comparison_iff Z u ha hv p).mp (hSchmidVilonen.out _ reg).1
  exact ⟨he.symm,rfl,normalize_comparisons Z u ha hv p he
    (hSchmidVilonen.out _ reg).2 (hWavefrontInduction.out _ reg)⟩

end WavefrontRow
end BMSZ.Theory
