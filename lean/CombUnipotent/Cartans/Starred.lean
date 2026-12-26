import CombUnipotent.Cartans.Ordered

/-! # Quaternionic blocks with the two different intermediate inductions -/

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

open SignedPerm Paired
variable {n : ℕ} (p : Nat.Partition n) (i : Branch) (P Q : YoungDiagram)

/-- Type C* induces through the full signed first factor. -/
def symplectic (S : Source) : Option Block :=
  if h : P.card + Q.card = S.rank then
    let φ := (even (Doubled (Fin n))).subtype.prodMap (MonoidHom.id (SignedPerm S.K))
    let A := outer (chosen p i) (Wreath.label (S.chart h) (part P) (part Q))
    let B := outer (pairedInduction n) (ind S.incl (characterLine S.χ))
    some (block A ((ind φ B).comp φ))
  else none

theorem height_symplectic (S : Source) :
    height (symplectic p i P Q S) = C_test p i S P Q := by
  unfold symplectic C_test
  split <;> rfl

/-- Type D* induces through the kernel of the product of both signs.
Keep the paired subgroup inside the even group. -/
def orthogonal (t a : ℕ) : Option Block :=
  if h : P.card + Q.card = (dSource t a).rank then
    let φ := bothEven (Doubled (Fin n)) (dSource t a).K
    let A := outer (chosen p i)
      (down (Wreath.label ((dSource t a).chart h) (part P) (part Q)))
    let B := outer (pairedInduction n) (dInduction t a)
    some (block A ((ind φ B).comp φ))
  else none

theorem height_orthogonal (t a : ℕ) :
    height (orthogonal p i P Q t a) = D_test p i t a P Q := by
  unfold orthogonal D_test
  split <;> rfl

end BMSZ.Counting.Cartans
