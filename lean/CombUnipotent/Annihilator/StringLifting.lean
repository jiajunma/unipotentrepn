import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Basic.Complex.Basic

/-! # Primitive vectors pass along injections in both directions on the image
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.StringOperator
open Module
open scoped Classical

variable {A V W : Type} [Ring A] [Algebra ℂ A] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (d : A →ₐ[ℂ] End ℂ V) (e : A →ₐ[ℂ] End ℂ W)
    (f : V →ₗ[ℂ] W) (hf : ∀ a x, f (d a x) = e a (f x))

include hf in
theorem pull_primitive (hi : Function.Injective f) (I : Submodule A A)
  (w : W) (hw : w ≠ 0) (hh : ∀ a ∈ I, e a w = 0) (hr : w ∈ LinearMap.range f) :
  ∃ v : V, v ≠ 0 ∧ ∀ a ∈ I, d a v = 0 := by
  obtain ⟨v, hv⟩ := hr
  refine ⟨v, ?_, ?_⟩
  · intro h
    apply hw
    rw [← hv, h, map_zero]
  · intro a ha
    apply hi
    rw [hf, hv, hh a ha, map_zero]

include hf in
theorem compose_primitive (hi : Function.Injective f) (I : Submodule A A)
  (v : V) (hv : v ≠ 0) (hh : ∀ a ∈ I, d a v = 0) :
  f v ≠ 0 ∧ ∀ a ∈ I, e a (f v) = 0 := by
  constructor
  · intro h
    exact hv (hi (h.trans (map_zero f).symm))
  · intro a ha
    rw [← hf a v, hh a ha, map_zero]

end BMSZ.Counting.Continuation.AV.StringOperator
