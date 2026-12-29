import CombUnipotent.Analysis.NativeRallisExact
import CombUnipotent.Analysis.NativeRallisTen

/-!
# External inputs for a fixed list of actual Rallis quotients

Construct both lists without assuming anything about full lifts or characters.
The ambient character test is the same for the two twists and for every lower
summand. Its additivity is proved on the indicated test space.
-/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity
open OscillatorChoice.Rallis Family Family.SiegelFactors CW.Images
open scoped Classical

variable {s : Kind} {xs : DualPart} {q : Signs} {A U R : ClassicalGroup}
  (Z : Rows s xs q A U R)

/-- Fix the lower diagrams on the selected upper blocks. The irreducibility
of the upper quotients is not needed to make this choice. -/
def entry (hc : s = .Cstar) (j : Lower xs) :
    LowerFamily.Entry (Z.doubled Z.index).d (LowerFamily.group j) :=
  Classical.choice (LowerFamily.replace _ (OscillatorChoice.phases
    (Z.doubled Z.index).standard) _ (OscillatorChoice.SignatureData.cover _)
    ((LowerFamily.kind j).trans (by rw [Z.signature]; exact hc.symm)))

def lowerPair (hc : s = .Cstar) (j : Lower xs) :=
  ((Z.entry hc j).row.scalarPair (OscillatorChoice.standard (Z.entry hc j).phases)).howePair

/-- Geometric list of pairs. None of the corresponding Howe statements is an input. -/
def scalarPairs : Set GoodCoinvariant.Pair :=
  Set.range Z.upper ∪ LowerPairs Z.problem

def support (_Z : Rows s xs q A U R) : LocalData :=
  Ordinary.support {R}

theorem no_pairs : Z.support.howePairs = ∅ := rfl

theorem no_siegel : Z.support.siegel = ∅ := rfl

theorem upper_mem (i : Cases s xs) : Z.upper i ∈ Z.scalarPairs := .inl ⟨i,rfl⟩

theorem lower_mem (hc : s = .Cstar) (j : Lower xs) (h : 0 < (LowerFamily.group j).sig.dim) :
    Z.lowerPair hc j ∈ Z.scalarPairs := .inr ⟨hc,j,h,rfl⟩

theorem characters_mem : Ordinary.characters R ∈ Z.support.characters R.G :=
  Ordinary.support_characters {R} rfl

/-- All upper and lower scalar pairs are actual normalized classical pairs. -/
theorem support_closed (Q : GoodCoinvariant.Pair) (e : Q ∈ Z.scalarPairs) : Q.Closed := by
  rcases e with ⟨i,rfl⟩|⟨hc,j,_,rfl⟩
  · exact ((Z.doubled i).d.scalarPair (Z.doubled i).standard).howeClosure
  exact ((Z.entry hc j).row.scalarPair (OscillatorChoice.standard
    (Z.entry hc j).phases)).howeClosure

/-- The only registered input concerns ordinary characters on the large group. -/
theorem support_iff :
    LocalAssumptions Z.support ↔ (Ordinary.characters R).Independent := by
  constructor
  · exact fun a ↦ a.characterIndependent _ Z.characters_mem
  intro hi
  exact (Ordinary.support_iff {R}).mpr (by rintro T (rfl : T = R); exact hi)

abbrev normalizedProblem := Z.problem

theorem lower_agrees (hc : s = .Cstar) (j : Lower xs) :
    lower Z.normalizedProblem hc j = Z.lowerPair hc j := rfl

theorem lower_scope : LowerPairs Z.normalizedProblem ⊆ Z.scalarPairs :=
  Set.subset_union_right

section
variable [a : LocalAssumptions Z.support]
include a

theorem decomposition : Z.normalizedProblem.Rallis :=
  Z.lemma_7_9 Z.characters_mem

theorem strict (hc : s = .Cstar) :
    Strict Z.normalizedProblem (LowerFamily.Z Z.normalizedProblem hc) :=
  lemma_7_9_d _ hc Z.characters_mem

end

theorem of_independent (hi : (Ordinary.characters R).Independent) :
    Z.normalizedProblem.Rallis ∧ ∀ hc : s = .Cstar,
      Strict Z.normalizedProblem (LowerFamily.Z Z.normalizedProblem hc) := by
  let := Z.support_iff.mpr hi
  exact ⟨Z.decomposition,Z.strict⟩

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Rows
