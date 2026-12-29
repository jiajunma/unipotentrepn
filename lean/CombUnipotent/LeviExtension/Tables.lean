import CombUnipotent.LeviExtension.InducedBound
import CombUnipotent.Theory.WavefrontPoint

/-! # Actual orbit tables on an arbitrary isotropic flag -/

noncomputable section
namespace BMSZ.Theory.LeviExtension
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.SectionTen.InductionStep.ClassicalGroup Analysis.SectionTen.Moment
open Analysis.SectionTen.HarishChandra Analysis.StarExact.Decay
open GoodIntegral.Generation GoodOscillator
open scoped Classical

open Module Orbit ClassicalSpace Isotropic Cycle.Stabilizer.FamilyBounds
attribute [local instance] jointModule joint_tower

open ClassicalSpace.PolarOrbit OrbitFibre OrbitFibre.Polarized
open Cycle Cycle.Stabilizer Cayley.KS

variable {S U : ClassicalGroup} {d : S.CoverData} {d' : U.CoverData}
  {X Y : Type} [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  {π : S.G →* (X →L[ℂ] X)} {ρ : U.G →* (Y →L[ℂ] Y)}
  {F : Layers S.V X} {M : Layers U.V Y}
  {P : Submodule ℂ U.V} (hp : Isotropic U.space P)
  {xs : DualPart} {v : SYD.Cycle}

open BMSZ.Moment.Signed

variable {s : Kind} (hs : RowType U.space s 0)
    (hS : S.sig.kind = s) (hU : U.sig.kind = s)
    (hsig : S.space.gradingSignature = hp.adapted.space.gradingSignature)

include hS hsig in
theorem source_labels (j) :
    j ∈ (orbitRanks S.space xs).points ↔
      j ∈ SignedAt s xs hp.adapted.space.gradingSignature := by
  rw [WavefrontRow.table,hS,hsig]

include hU in
theorem target_labels (j) :
    j ∈ (orbitRanks U.space xs).points ↔ j ∈ SignedAt s xs U.space.gradingSignature := by
  rw [WavefrontRow.table,hU]

include hs hS hsig in
theorem source_table (m : OrbitCycle hp.adapted.space xs) :
    (RealClasses.encode m).support ⊆ (orbitRanks S.space xs).points := by
  apply Weak.table_support (A := S)
  rw [hS,hsig]
  exact RealClasses.encode_over (hp.adapted.row hs) m

include hs hU in
theorem target_table (n : OrbitCycle U.space xs) :
    (RealClasses.encode n).support ⊆ (orbitRanks U.space xs).points := by
  apply Weak.table_support (A := U)
  rw [hU]
  exact RealClasses.encode_over hs n

end BMSZ.Theory.LeviExtension
