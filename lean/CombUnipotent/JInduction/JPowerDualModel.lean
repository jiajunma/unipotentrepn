import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Restriction of the invariant form to the full Cartan in its second argument. -/
def symmetricCovector (K : D.InvariantForm) (x : B.h) : B.Weight :=
  (K.form x.val).comp B.h.toSubmodule.subtype

/-- Pure polynomial defined by the covector at one Cartan element. -/
def symmetricKernel (K : D.InvariantForm) (d : ℕ) (x : B.h) :
    ↥(Powers.space (E := B.h) ⊤ d) :=
  ⟨(⇑(symmetricCovector K x) : B.h → ℂ) ^ d, Powers.pure Submodule.mem_top d⟩

/-- Evaluation of a homogeneous polynomial at the given point. -/
def symmetricEvaluation (d : ℕ) (x : B.h) :
    Dual ℂ ↥(Powers.space (E := B.h) ⊤ d) :=
  (LinearMap.proj x).comp (Powers.space (E := B.h) ⊤ d).subtype

/-- Transpose a functional against the pure powers, initially into all functions. -/
def symmetricFunctional (K : D.InvariantForm) (d : ℕ) :
    Dual ℂ ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] (B.h → ℂ) where
  toFun f x := f (symmetricKernel K d x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BMSZ.Counting.Continuation.AV.Flag.Roots
