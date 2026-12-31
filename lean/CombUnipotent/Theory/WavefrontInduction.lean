import CombUnipotent.Theory.WavefrontModel

/-! # Barbasch at the inducing flag of the open cell -/

noncomputable section
namespace BMSZ.Theory
open Module BMSZ.Orbit BMSZ.ClassicalSpace BMSZ.Cayley.KS
open Analysis Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.SectionTen.Moment.Cycle Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.SectionTen.InductionStep BMSZ.Moment.Signed OrbitFibre OrbitFibre.Polarized
open scoped Classical

namespace WavefrontRow

variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} {F : A.Family U R s xs q} (u : F.Coordinates k)

/-- Formula (9.38) in the actual family, with all support and index
computations supplied by the geometric induction theorem. -/
theorem supported_sum (h : Setup s xs q) (m : real_source u) :
    ∃ a, at_support u m a ∧
      (flag u).orbitMap s.dual (DualPart.momentDescent xs (q.1+q.2)) m =
        ∑ z ∈ m.support, m z • a z := by
  obtain ⟨hk,hb⟩ := ranges u h
  have ht := row_type (F := F) (k := k)
  let a : contributions u := fun z ↦
    (flag u).orbitMap s.dual (DualPart.momentDescent xs (q.1+q.2)) (Finsupp.single z 1)
  have ha : at_support u m a := by
    intro z _
    induction z using Quotient.inductionOn with
    | _ z =>
      exact ⟨z.val,z.prop.1,z.prop.2,rfl,(flag u).geometric_basis ht hk hb z.prop.1 z.prop.2⟩
  exact ⟨a,ha,((flag u).geometric_eq_938 ht hk hb m a ha).symm⟩

section
variable {A U R : InductionStep.ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams A U R s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
variable {π : A.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  (p : Pair Z u π ρ)
  {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (reg : model Z u p ∈ D.parabolics)
  {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
include reg ha

/-- The target filtration lies over the induced complex orbit closure.
No inclusion in the saturation of the source variety is used. -/
theorem target_bounded :
    bounded (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) p.M.Gr :=
  ((ParabolicModel.comparisons reg).2 () (source_bounded Z u p ha)).1

theorem target_formula (h : Setup s xs q) :
    p.target = (flag u).orbitMap s.dual (DualPart.momentDescent xs (q.1+q.2)) p.source := by
  obtain ⟨hk,hb⟩ := ranges u h
  have ht := row_type (F := Z.family) (k := k)
  exact ((ParabolicModel.comparisons reg).2 () (source_bounded Z u p ha)).2 _
    (((flag u).geometric_rule_iff ht hk hb).mpr rfl)

theorem induced (h : Setup s xs q) :
    ∃ a, at_support u p.source a ∧
      p.target = ∑ z ∈ p.source.support, p.source z • a z := by
  rw [target_formula Z u p reg ha h]
  exact supported_sum u h p.source

end

end WavefrontRow
end BMSZ.Theory
