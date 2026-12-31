import CombUnipotent.Unitary.MixedLevi
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Block

/-! # Isometries of the three blocks of a unitary Levi

The two extreme spaces are in duality. Their bases are dual Witt frames.
The middle form has its specified signature. All spaces may have dimension zero.
-/

noncomputable section

namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature Matrix

abbrev OuterVec (m : ℕ) := Fin m → ℂ

abbrev WittVec (m : ℕ) (g : GroupLabel) := OuterVec m × V g × OuterVec m

variable {m : ℕ} {g : GroupLabel}

/-- The pairing of opposite frame spaces, linear in the first variable. -/
def dualValue (x y : OuterVec m) : ℂ := star y ⬝ᵥ x

/-- The ambient Hermitian form in Witt coordinates. -/
def wittValue (g : GroupLabel) (x y : WittVec m g) : ℂ :=
  dualValue x.1 y.2.2 + Q g x.2.1 y.2.1 + dualValue x.2.2 y.1

/-- The direct action of the three matrices before imposing isometry. -/
def wittAction (g : GroupLabel) (A : Outer m) (B : Sq g) (C : Outer m)
    (x : WittVec m g) : WittVec m g :=
  (A *ᵥ x.1, B *ᵥ x.2.1, C *ᵥ x.2.2)

/-- Evaluation on the index type of the three-block matrix. -/
def pack (g : GroupLabel) (x : WittVec m g) : Blocks m g → ℂ :=
  Sum.elim x.1 (Sum.elim x.2.1 x.2.2)

/-- The matrix before using the relationship between the first and last actions. -/
def triple (g : GroupLabel) (A : Outer m) (B : Sq g) (C : Outer m) :
    Matrix (Blocks m g) (Blocks m g) ℂ :=
  fromBlocks A 0 0 (fromBlocks B 0 0 C)

/-- Isometry on all pairs of vectors in the full space. -/
def Preserves (g : GroupLabel) (A : Outer m) (B : Sq g) (C : Outer m) : Prop :=
  ∀ x y : WittVec m g, wittValue g (wittAction g A B C x) (wittAction g A B C y) =
    wittValue g x y

/-- The full block equations with an independent third action and central coordinate. -/
def BlockPoint (g : GroupLabel) (A : Outer m) (B : Sq g) (C : Outer m) (z : ℂˣ) : Prop :=
  Preserves g A B C ∧ if g.1 then z.val ^ 2 = (triple g A B C).det else z.val = 1

end BMSZ.TypeA.Induction.Hermitian
