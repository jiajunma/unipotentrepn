import CombUnipotent.CountingProof.StringParity
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # The dual standard spaces of Counting, Section 2.3

The argument n is the complex rank in the paper. Quaternionic GL
requires even n. The dual of the real metaplectic group has an
alternating form in dimension 2n. For the four linear duals we
use the zero form so that the preservation condition is vacuous.
The quotient by the two scalar signs is imposed separately.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots

inductive FormKind
  | linear | alternating | orthogonal
  deriving DecidableEq

def formKind : Family → FormKind
  | .classical .B | .classical .M => .alternating
  | .classical .D | .classical .Dstar | .classical .C | .classical .Cstar => .orthogonal
  | _ => .linear

def dimension (n : ℕ) : Family → ℕ
  | .classical .C | .classical .Cstar => 2*n+1
  | .classical _ => 2*n
  | _ => n

theorem principal_size (n : ℕ) (f : Family) : (principalRows n f).sum = dimension n f := by
  cases f with
  | classical s => cases s <;> simp [principalRows, dimension] <;> split <;> simp <;> omega
  | _ => simp [principalRows, dimension]; split <;> simp_all

structure Model (n : ℕ) (f : Family) (V : Type*) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] where
  size : finrank ℂ V = dimension n f
  quaternionic : f = .AH → n % 2 = 0
  B : LinearMap.BilinForm ℂ V
  linear : formKind f = .linear → B = 0
  alternating : formKind f = .alternating → B.Nondegenerate ∧ B.IsAlt
  orthogonal : formKind f = .orthogonal → B.Nondegenerate ∧ B.IsSymm

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def lie (D : Model n f V) : LieSubalgebra ℂ (Module.End ℂ V) :=
  skewAdjointLieSubalgebra D.B

theorem mem_lie (D : Model n f V) (X : Module.End ℂ V) :
    X ∈ lie D ↔ D.B.IsSkewAdjoint X := D.B.mem_skewAdjointSubmodule X

theorem lie_linear (D : Model n f V) (hf : formKind f = .linear) : lie D = ⊤ := by
  apply top_unique
  intro X _
  rw [mem_lie, D.linear hf]
  exact fun _ _ ↦ rfl

end BMSZ.Counting.DualGroup
