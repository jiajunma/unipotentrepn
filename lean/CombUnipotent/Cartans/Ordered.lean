import CombUnipotent.Cartans.Orbits

/-! # The ordered and restricted Cartan blocks of Propositions 8.1 and 8.2 -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
variable {G H V W : Type} [Group G] [Group H] [Finite G] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

open Paired
variable (S : Source) (P Q : YoungDiagram) (i : Branch)

def full : Option Block :=
  if h : P.card + Q.card = S.rank then
    some (block (Wreath.label (S.chart h) (part P) (part Q)) (ind S.incl (characterLine S.χ)))
  else none

theorem height_full : height (full S P Q) = S.mult P Q := by
  unfold full Source.mult
  split
  · next h =>
    exact (hom_symm (Wreath.label (S.chart h) (part P) (part Q))
      (ind S.incl (characterLine S.χ))).trans (ind_hom _ _ _)
  · rfl

def diag : Option Block :=
  if h : P.card + P.card = S.rank then
    let d := (half _).symm.trans (S.chart h)
    let φ := (rename d.symm).comp S.incl
    some (block (chosen (part P) i)
      ((ind φ (characterLine S.χ)).comp (even _).subtype))
  else none

theorem height_diag : height (diag S P i) = S.diagTest P i := by
  unfold diag Source.diagTest
  split <;> rfl

def off : Option Block :=
  if h : P.card + Q.card = S.rank then
    some (block (evenLabel (S.chart h) (part P) (part Q))
      ((ind S.incl (characterLine S.χ)).comp (even _).subtype))
  else none

theorem height_off : height (off S P Q) = S.pairTest P Q := by
  unfold off Source.pairTest
  split <;> rfl

/-- Restrict the whole signed inducing representation to the even group.
There is no modification of the individual factors of its source. -/
def restricted : Option Block :=
  if P = Q then diag S P i else off S P Q

theorem height_restricted : height (restricted S P Q i) = S.evenTest P Q i := by
  unfold restricted Source.evenTest
  split
  · exact height_diag _ _ _
  · exact height_off _ _ _

end BMSZ.Counting.Cartans
