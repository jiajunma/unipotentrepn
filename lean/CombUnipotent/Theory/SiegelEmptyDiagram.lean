import CombUnipotent.Theory.SiegelEmptyGroup

/-! # The lower diagram shares both block embeddings of the upper family -/

noncomputable section

namespace BMSZ.Theory.SiegelEmpty
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.Symplectic.Two.Inactive ClassicalSpace RootDensity
open ClassicalGroup.Family

variable {A U R : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  (F : ClassicalGroup.Family A U R s xs q) (hc : s = .Cstar)
  (i : Cases s xs)
variable (Z : Source)

def diagram (F : ClassicalGroup.Family A U R s xs q) (hc : s = .Cstar)
    (i : Cases s xs) (Z : Source) : ClassicalGroup.Diagram Z.S A U R 0 0 0 := by
  letI := Z.first_zero A
  letI := Z.second_zero U
  letI := Z.second_zero R
  exact {
    first := oscillator _
    second := oscillator _
    ambient := oscillator _
    D := pair _ _ (Z.dual A (left F hc i))
    D' := pair _ _ (Z.dual U (right F hc i)).symm
    D₀ := pair _ _ (Z.dual R (SiegelRankOne.large hc i F)).symm
    src := by rw [Z.kind]; exact left F hc i
    tgt := by rw [Z.kind]; exact right F hc i
    mp := (F.d i).mp
    space := (F.d i).space
    j := (F.d i).j
    ι := (F.d i).ι
    diagonal := (F.d i).diagonal
    genuine := (F.d i).genuine }

theorem phases : (diagram F hc i Z).Phases := by
  have := Z.first_zero A
  have := Z.second_zero U
  have := Z.second_zero R
  have ha := left F hc i
  have hu := right F hc i
  have hr := SiegelRankOne.large hc i F
  have hs : Quaternionic Z.S := .inl Z.kind
  exact {
    middle := Z.cover
    source := (F.phase i).source
    target := (F.phase i).target
    large := (F.phase i).large
    first := .ofOscillator (input Z.S A (Z.dual A ha) hs (.inr ha))
    second := .ofOscillator (input U Z.S (Z.dual U hu).symm (.inr hu) hs)
    ambient := .ofOscillator (input R Z.S (Z.dual R hr).symm (.inr hr) hs) }

def residue (F : ClassicalGroup.Family A U R s xs q) (hc : s = .Cstar)
    (hk : xs.sum = 2) (i : Cases s xs) (Z : Source) : F.Residue (Lower xs) where
  H _ := Z.S
  l _ := 0
  m _ := 0
  n _ := 0
  d _ := diagram F hc i Z
  phase _ := phases F hc i Z
  kind _ := Z.kind
  size _ := by rw [Z.size,hk]
  left _ := F.left i
  right _ := F.right i

end BMSZ.Theory.SiegelEmpty
