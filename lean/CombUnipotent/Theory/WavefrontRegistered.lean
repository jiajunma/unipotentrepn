import CombUnipotent.Theory.WavefrontInduction

/-! # The two actual cycle comparisons from one registered parabolic -/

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

/-- Direct form of the input to the transfer at (10.6). The bound on the
target is obtained on this very filtration by the second classical theorem. -/
def realCycles (h : Setup s xs q) : Weak.RealCycles Z u π ρ :=
  let sv := (ParabolicModel.comparisons reg).1
  let hs := source_bounded Z u p ha
  let ht := target_bounded Z u p reg ha
  Weak.RealCycles.of_comparison Z u p.source p.target
    ⟨p.L,p.left,hs,source_coefficients Z u p sv hs⟩
    ⟨p.M,p.right,ht,target_coefficients Z u p sv ht⟩ (induced Z u p reg ha h)

/-- Compatibility with the chart carrying the more precise statement
about saturation of the entire associated variety. -/
def parabolicCycles (h : Setup s xs q)
    (hi : Weak.induction_inclusion u (Z.phase k).source (Z.phase i).target π ρ) :
    Weak.ParabolicCycles Z u π ρ where
  source := p.source
  target := p.target
  L := p.L
  M := p.M
  left := p.left
  right := p.right
  included := hi
  source_sv := source_coefficients Z u p (ParabolicModel.comparisons reg).1 (source_bounded Z u p ha)
  target_sv :=
    target_coefficients Z u p (ParabolicModel.comparisons reg).1 (target_bounded Z u p reg ha)
  induced := induced Z u p reg ha h

include reg ha in
theorem compatible (h : Setup s xs q)
    (hi : Weak.induction_inclusion u (Z.phase k).source (Z.phase i).target π ρ) :
    Weak.ParabolicCycles.realCycles Z u h ha (parabolicCycles Z u p reg ha h hi) =
      realCycles Z u p reg ha h := rfl

end WavefrontRow
end BMSZ.Theory
