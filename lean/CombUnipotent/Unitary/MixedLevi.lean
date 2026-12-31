import CombUnipotent.Fock.CovariantSignature
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Field.Basic

/-! # Levi block coordinates for the two unitary groups

Use the basis consisting of an isotropic frame, the residual Hermitian
space and the dual frame. The group on the residual space includes its
own central coordinate, even when both signature entries are zero.
-/

noncomputable section
namespace BMSZ.TypeA.Induction.Hermitian
open BMSZ.UnitaryFock BMSZ.UnitaryFock.Covariant.Signature Matrix
open scoped ComplexConjugate

abbrev Outer (m : ℕ) := Matrix (Fin m) (Fin m) ℂ

abbrev Blocks (m : ℕ) (g : GroupLabel) := Fin m ⊕ (Axis g ⊕ Fin m)

variable {m : ℕ} {g : GroupLabel}

/-- The ordinary block and the inverse adjoint occupy opposite corners. -/
def diagonal (h : (Outer m)ˣ) (v : (Sq g)ˣ) :
    Matrix (Blocks m g) (Blocks m g) ℂ :=
  fromBlocks h.val 0 0 (fromBlocks v.val 0 0 (h⁻¹).valᴴ)

/-- The phase of a nonzero complex scalar, with values in the units. -/
def unitPhase : ℂˣ →* ℂˣ :=
  MonoidHom.id _ / Units.map
    ((algebraMap ℝ ℂ).toMonoidHom.comp (normHom : ℂ →*₀ ℝ).toMonoidHom)

/-- Only the covered group needs the determinant phase of the outer block. -/
def correction (m : ℕ) (δ : Bool) : (Outer m)ˣ →* ℂˣ :=
  if δ then unitPhase.comp GeneralLinearGroup.det else 1

/-- Full Levi data, including the phase equation of the three-block matrix. -/
def InLevi (m : ℕ) (g : GroupLabel) (x : (Outer m)ˣ × (Sq g)ˣ × ℂˣ) : Prop :=
  Unitary g x.2.1.val ∧
    if g.1 then x.2.2.val ^ 2 = (diagonal x.1 x.2.1).det else x.2.2.val = 1

/-- The block coordinates of the outer linear group and the residual pair. -/
def assemble (m : ℕ) (g : GroupLabel) (x : (Outer m)ˣ × group g) :
    (Outer m)ˣ × (Sq g)ˣ × ℂˣ :=
  (x.1, x.2.val.1, x.2.val.2 * correction m g.1 x.1)

end BMSZ.TypeA.Induction.Hermitian
