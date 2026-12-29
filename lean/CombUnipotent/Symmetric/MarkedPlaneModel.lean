import CombUnipotent.Symmetric.MarkedMatrixUnit
import Mathlib.Data.Complex.Basic

/-! # A determinant-one two-plane block and its off-diagonal tangent directions -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module
open scoped ComplexConjugate

def unitPair (a b : ℂ) : Prop := a * conj a + b * conj b = 1

def planeAct {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (i j : Fin n) (a b : ℂ) : End ℂ V :=
  1 + (a - 1) • matrixUnit B i i + b • matrixUnit B i j -
    conj b • matrixUnit B j i + (conj a - 1) • matrixUnit B j j

def planeDir {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : Basis (Fin n) ℂ V) (i j : Fin n) (u : ℂ) : End ℂ V :=
  u • matrixUnit B i j - conj u • matrixUnit B j i

end BMSZ.Counting.Symmetric.Marked.Cartan
