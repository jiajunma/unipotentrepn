import CombUnipotent.Theory.WavefrontRegistered
import CombUnipotent.Analysis.IntegralCycleFamilyAdjoint

/-! # The registered cycles are determined by the preceding marked row -/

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
  {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (reg : model Z u p ∈ D.parabolics)
  {v : ILS.MarkedCycle}
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [T2Space X]
  (hg : InductionStep.Genuine A.native.defining π)
  (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (h : Setup s xs q)

include reg ha hg hv h

/-- The registered source wavefront cycle is forced even when its good
filtration was chosen independently of the preceding marked reading. -/
theorem source_eq : p.source = source_classes u v := by
  let d := (Z.phase k).source
  let ys := DualPart.momentDescent xs (q.1+q.2)
  have e : (Weak.actual d ys).has π (MYD.forget v) := ⟨π,v,rfl,ha,rfl⟩
  have e' := Weak.actual_of_rank d ys hg (Weak.adjoint d ha.1) ha.1 ha.2.1
    (realCycles Z u p reg ha h).source_sv
  exact (source_unique u hv p.source).mp
    ((Weak.actual d ys).equiv e' e (ContinuousLinearEquiv.refl ℂ X) (fun _ _ ↦ rfl))

theorem target_eq :
    p.target = (flag u).orbitMap s.dual (DualPart.momentDescent xs (q.1+q.2))
      (source_classes u v) := by
  rw [target_formula Z u p reg ha h,source_eq Z u p reg ha hg hv h]

theorem target_encoding : RealClasses.encode p.target = InducedWeak s xs q v := by
  obtain ⟨a,ha',he⟩ := induced Z u p reg ha h
  have hm := (source_unique u hv p.source).mpr (source_eq Z u p reg ha hg hv h)
  rw [he]
  exact transfer_at u h hv hm ha'

/-- This is the target action of the same pair. Neither a choice of a
new wavefront model nor a conclusion about the current lift is needed. -/
theorem target_ranked :
    ranked (Z.phase i).target (doubledOrbit s xs (q.1+q.2)) ρ (InducedWeak s xs q v) := by
  rw [← target_encoding Z u p reg ha hg hv h]
  exact (realCycles Z u p reg ha h).target_sv

end WavefrontRow
end BMSZ.Theory
