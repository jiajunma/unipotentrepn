import CombUnipotent.Analysis.NativeRallisFixedSplit

/-! # A simultaneous family with the prescribed block maps -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open Moment.Cycle.Stabilizer.FamilyBounds
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}

namespace Fixed
variable (Z : Fixed s xs q A U R)

def pair (i : Cases s xs) : SchrödingerPair (Z.group i) A :=
  Classical.choice (schrodinger_exists (standardGroup_cover (sig Z.aux i)) Z.block.source
    (by rw [Z.src,Z.kind]))

def doubled (i : Cases s xs) : Doubling (Z.pair i) Z.block :=
  (Z.pair i).doubling Z.block (by rw [Z.tgt,Z.kind])

/-- The determinant flag does not enter either oscillator choice. -/
theorem same_pair {i j : Cases s xs} (e : i.val.1 = j.val.1) :
    HEq (Z.doubled i) (Z.doubled j) := by
  rcases i with ⟨⟨a,b⟩,h⟩
  rcases j with ⟨⟨c,d⟩,g⟩
  change a = c at e
  subst c
  rfl

def upper (i : Cases s xs) :=
  ((Z.doubled i).d.scalarPair (Z.doubled i).standard).howePair

/-- Irreducibility is deduced for the diagrams with common block maps. -/
def diagrams : Weak.Diagrams A U R s xs q Z.index where
  source := Z.source
  final := Z.final
  S := Z.group
  kind i := by rw [Z.signature]; rfl
  signs i := by rw [Z.signature]; rfl
  l i := (Z.pair i).dim
  m i := (Z.doubled i).m
  n i := (Z.doubled i).n
  d i := (Z.doubled i).d
  phase i := OscillatorChoice.phases (Z.doubled i).standard
  left i := (Z.doubled i).source.trans (Z.doubled _).source.symm
  right i := (Z.doubled i).target.trans (Z.doubled _).target.symm
  cont := by rw [(Z.doubled _).target]; exact Z.block.cont_ι
  simple i := (Z.doubled i).d.scalar_irreducible (Z.doubled i).standard (Z.appears i)

abbrev family := Z.diagrams.family

theorem maps : Z.family.j = Z.block.j ∧ Z.family.ι = Z.block.ι :=
  ⟨(Z.doubled Z.index).source,(Z.doubled Z.index).target⟩

end Fixed
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
