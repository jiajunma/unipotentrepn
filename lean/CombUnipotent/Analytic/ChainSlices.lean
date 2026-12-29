import CombUnipotent.Analytic.ChainSigns
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Decomposition of the strings by their exponential signs -/

noncomputable section

namespace BMSZ.Counting.Analytic
open Module LinearMap BMSZ.Orbit
open scoped Classical

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Retain the entire row or the zero subspace, according to its sign. -/
def chainSlice (H : ℕ → Submodule ℂ V) (i : ℕ) (s : ℂ) :
    Submodule ℂ (Fin (i+1) → H i) :=
  if (-1 : ℂ)^i = s then ⊤ else ⊥

/-- Embed the product of the retained rows in the full string coordinates. -/
def chainSliceIn (H : ℕ → Submodule ℂ V) (m : ℕ) (s : ℂ) :
    (∀ i : Fin m, chainSlice H i.val s) →ₗ[ℂ] ChainSpace H m where
  toFun x i := (x i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BMSZ.Counting.Analytic
