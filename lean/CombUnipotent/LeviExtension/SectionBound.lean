import CombUnipotent.LeviExtension.FourCases
import CombUnipotent.Analysis.IntegralCycleFamilyParabolicVariety

/-! # Orbit bound for normalized induction of a linear character -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

open Module Orbit ClassicalSpace Isotropic Cycle.Stabilizer.FamilyBounds
attribute [local instance] jointModule joint_tower

open Cycle Cycle.Stabilizer BMSZ.Orbit.MYD BMSZ.Orbit.SYD _root_.ILS
open BMSZ.ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open BMSZ.Cayley.KS

variable {S U A : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {i k : Cases s xs} (Z : Weak.Diagrams S U A s xs q i) (u : Z.family.Coordinates k)
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {ρ : U.G →* (Y →L[ℂ] Y)}
  {F : Layers S.V X} {M : Layers U.V Y} {v : MarkedCycle}

variable {π : S.G →* (X →L[ℂ] X)}
  (h : Setup s xs q)
  (w : (assignment (Z.phase k).source (DualPart.momentDescent xs (q.1+q.2))).has π v)
  (hi : Weak.induction_inclusion u (Z.phase k).source (Z.phase i).target π ρ)

include h w hi

/-- The general support inclusion for a linear character gives the
required bound on every good filtration of the normalized induction. -/
theorem section_bound
    (g : Layers.Good (U.native.paths (Z.phase i).target.finite) U.native.K.subtype ρ M) :
    WavefrontRow.bounded (orbitRanks U.space (doubledOrbit s xs (q.1+q.2))) M.Gr := by
  obtain ⟨_, f, _⟩ := FamilyBounds.ranks _ w
  exact Weak.induced_support u h (Z.phase k).source (Z.phase i).target w f g
    (Weak.support_of_induction u w f g hi)

variable {D : LocalData} [hFamilySchmidVilonen : Fact (LocalData.FamilySchmidVilonenOn D)]
  [hTopWavefront : Fact (LocalData.TopWavefrontOn D)]
  (r : WavefrontRow.Pair Z u π ρ)

/-- Both inputs concern the same pair. Nothing about induction of signed
diagrams or a target bound is required of the real character data. -/
def section_cycles
    (sv : WavefrontRow.model Z u r ∈ D.characterFamilies)
    (hw : WavefrontRow.model Z u r ∈ D.topFamilies) :
    Weak.RealCycles Z u π ρ :=
  WavefrontRow.of_split Z u r h w (hFamilySchmidVilonen.out _ sv)
    (fun _ _ ↦ section_bound Z u h w hi r.right) (hTopWavefront.out _ hw)

end BMSZ.Theory.LeviExtension
