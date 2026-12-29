import CombUnipotent.CountingProof.DualRows
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Semisimplicity of the neutral element

The eigenbasis in the given representation furnishes an annihilator
with one factor per distinct eigenvalue. This verifies the semisimplicity
condition of Counting, Definition 2.4(a), in the standard representation
without adjoining any semisimplicity hypothesis.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V} {xs : DualPart}

open Polynomial

theorem semisimple_of_basis {ι : Type*} [Fintype ι] (T : Module.End ℂ V)
    (b : Basis ι ℂ V) (c : ι → ℂ) (h : ∀ i, T (b i) = c i • b i) :
    T.IsSemisimple := by
  classical
  let s := Finset.univ.image c
  let p : ℂ[X] := ∏ z ∈ s, (X - C z)
  have hp : p.Separable :=
    (separable_prod_X_sub_C_iff' (s := s) (f := id)).mpr fun _ _ _ _ hxy ↦ hxy
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree ?_
  apply b.ext
  intro i
  have hi : c i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have he : p.eval (c i) = 0 := by
    rw [show p = ∏ z ∈ s, (X - C z) from rfl, eval_prod]
    exact Finset.prod_eq_zero hi (by simp)
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (h i), he, zero_smul]
  rfl

theorem neutral_semisimple (A : Triple D) : A.H.val.IsSemisimple := by
  obtain ⟨xs, h, _⟩ := triple_has_rows A
  obtain ⟨b, hb⟩ := rows_basis A h
  exact semisimple_of_basis A.H.val b _ hb

theorem half_semisimple (A : Triple D) :
    ((2 : ℂ)⁻¹ • A.H : lie D).val.IsSemisimple :=
  Module.End.IsSemisimple_smul _ (neutral_semisimple A)

end BMSZ.Counting.DualGroup
