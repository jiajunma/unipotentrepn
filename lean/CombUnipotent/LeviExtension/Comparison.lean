import CombUnipotent.LeviExtension.Tables
import CombUnipotent.Theory.WavefrontModel

/-! # The two actual graded modules and top character cycles -/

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

variable (f : Layers.Good (S.native.paths d.finite) S.native.K.subtype π F)
    (g : Layers.Good (U.native.paths d'.finite) U.native.K.subtype ρ M)
    (m : OrbitCycle hp.adapted.space xs)
    (n : OrbitCycle U.space (induceComplex s (finrank ℂ P) xs))

/-- One pair of representations and one flag. The two classes
and their domains are computed on the given good filtrations.
Only the two real cycles are supplied as character data. -/
def comparison : ParabolicModel := by
  have := Polarized.graded_noetherian f
  have := Polarized.graded_noetherian g
  exact {
    V := U.V
    C := U.space
    s := s
    hs := hs
    P := P
    hp := hp
    xs := xs
    source := WavefrontRow.point (orbitRanks S.space xs) (hp.adapted.row hs)
      (source_labels hp hS hsig) F.Gr m
    target := WavefrontRow.point (orbitRanks U.space _) hs (target_labels hU) M.Gr n
    Levi := Unit
    restriction _ := ()
    normalized _ := () }

include f in
theorem source_bound (w : (Weak.actual d xs).has π v) :
    WavefrontRow.bounded (orbitRanks S.space xs) F.Gr := by
  obtain ⟨a,ha,rfl⟩ := WavefrontRow.marked d xs w
  exact Weak.rank_support (d := d) f (Weak.bounded_source d ha f)

theorem encoded_source (w : (Weak.actual d xs).has π v)
    (sv : (comparison (d := d) (d' := d') hp hs hS hU hsig f g m n).SchmidVilonen) :
    RealClasses.encode m = v := by
  have := Polarized.graded_noetherian f
  have h := source_bound f w
  have r := WavefrontRow.open_coefficients (orbitRanks S.space xs) (hp.adapted.row hs)
    (source_labels hp hS hsig) F.Gr m h sv.1
  exact SquareRoot.reads_unique _ (Weak.reads_of_support _ (source_table hp hs hS hsig m) h r)
    (WavefrontRow.read d xs w f)

theorem target_reading
    (h : WavefrontRow.bounded (orbitRanks U.space (induceComplex s (finrank ℂ P) xs)) M.Gr)
    (sv : (comparison (d := d) (d' := d') hp hs hS hU hsig f g m n).SchmidVilonen) :
    (orbitRanks U.space (induceComplex s (finrank ℂ P) xs)).reads M.Gr
      (RealClasses.encode n) := by
  have := Polarized.graded_noetherian g
  exact Weak.reads_of_support _ (target_table hs hU n) h
    (WavefrontRow.open_coefficients _ hs (target_labels hU) M.Gr n h sv.2)

end BMSZ.Theory.LeviExtension
