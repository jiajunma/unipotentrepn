import CombUnipotent.Theory.WavefrontChanges

/-! # Uniqueness of the two real cycles at fixed filtrations -/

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

variable (p : Pair Z u π ρ)
  {D : LocalData} [hSchmidVilonen : Fact (LocalData.SchmidVilonenOn D)]
  [hWavefrontInduction : Fact (LocalData.WavefrontInductionOn D)] (reg : model Z u p ∈ D.parabolics)
  (ha : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  [IsTopologicalAddGroup X] [PolynormableSpace ℂ X] [T2Space X]
  (hg : InductionStep.Genuine A.native.defining π)
  (hv : v ∈ MYD.fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (h : Setup s xs q)

include reg ha hg hv h

/-- The registered pair can be recovered from its two filtrations once
the preceding row is known. The comparison inputs are still required
on the original pair to prove this identification. -/
theorem pair_eq :
    p = canonical Z u v p.left p.right := by
  have hs := source_eq Z u p reg ha hg hv h
  have ht := target_eq Z u p reg ha hg hv h
  cases p with
  | mk m n L M f g =>
    change m = _ at hs
    change n = _ at ht
    subst m n
    rfl

theorem canonical_registered :
    model Z u (canonical Z u v p.left p.right) ∈ D.parabolics := by
  rw [← pair_eq Z u v p reg ha hg hv h]
  exact reg

end WavefrontRow
end BMSZ.Theory
