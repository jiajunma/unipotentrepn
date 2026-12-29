import CombUnipotent.Analysis.NativeRallisReblock

/-! # An auxiliary split with the original ambient actions -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

namespace Fixed
variable (Z : Fixed s xs q A U R)

def referenceRows : Rows s xs (small s) Z.refFirst Z.refSecond R :=
  ⟨Z.aux,Z.reference,standardGroup_sig _,standardGroup_sig _⟩

/-- The large and intermediate groups, their dual pair and both
determinant indices are literally unchanged. -/
def referenceDiagrams : Weak.Diagrams Z.refFirst Z.refSecond R s xs (small s) Z.index where
  source := Z.referenceRows.diagrams.source
  final := Z.referenceRows.diagrams.final
  S := Z.group
  kind := Z.kind
  signs := Z.diagrams.signs
  l := Z.referenceRows.diagrams.l
  m := Z.referenceRows.diagrams.m
  n := Z.diagrams.n
  d i := reblock (Z.referenceRows.diagrams.d i) (Z.diagrams.d i)
  phase i := reblock_phases _ _ (Z.referenceRows.diagrams.phase i) (Z.diagrams.phase i)
  left i := Z.referenceRows.diagrams.left i
  right i := Z.referenceRows.diagrams.right i
  cont := Z.referenceRows.diagrams.cont
  simple := Z.diagrams.simple

abbrev refFamily := Z.referenceDiagrams.family

theorem identical (i : Cases s xs) :
    (Z.refFamily.d i).ambient = (Z.family.d i).ambient ∧
      Z.refFamily.χ i = Z.family.χ i ∧ Z.refFamily.action i = Z.family.action i :=
  ⟨rfl,rfl,rfl⟩

def refChart := Z.refFamily.coordinates Z.index Z.aux (Submodule.zero_mem _)

def refFactors : Z.refFamily.SiegelFactors :=
  Directional.factors Z.refChart (SiegelCharacter.ambient_positive Z.aux
    (Submodule.zero_mem _) Z.refFamily Z.index) (SiegelSeed.seed Z.refChart)

def refProblem : Family.SiegelProblem where
  A := Z.refFirst
  U := Z.refSecond
  R := R
  s := s
  xs := xs
  q := small s
  family := Z.refFamily
  setup := Z.aux
  supported := ⟨0,Submodule.zero_mem _⟩
  twist _ := rfl
  factors := Z.refFactors

end Fixed
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
