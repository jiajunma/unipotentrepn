import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.LinearAlgebra.Basis.Defs
import CombUnipotent.JInduction.JColumnExpand

noncomputable section

namespace BMSZ.Counting.JInduction

open Module
open scoped Classical ComplexConjugate MonoidAlgebra

variable {G X Y : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {ι : Type}

/-- Vanishing on the contragredient kills every inverse translate. -/
theorem column_inverse_sum [Fintype G] (a : G → ℂ) (P : Representation ℂ G X) (hz : P.dual.asAlgebraHom (∑ g, a g • MonoidAlgebra.single g (1 : ℂ)) = 0) (f : Dual ℂ X) (x : X) (t : G) : (∑ g, a g * f (P (t*g⁻¹) x)) = 0 := by
  have h := column_action_expansion a P.dual (f.comp (P t))
  rw [hz, LinearMap.zero_apply] at h
  have h' := congrArg (fun l : Dual ℂ X => l x) h.symm
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h'
  calc
    (∑ g, a g * f (P (t * g⁻¹) x)) =
        ∑ g, a g * (P.dual g (f.comp (P t))) x := by
      refine Finset.sum_congr rfl ?_
      intro g hg
      have hv : f (P (t * g⁻¹) x) = (P.dual g (f.comp (P t))) x := by
        change f (P (t * g⁻¹) x) = f (P t (P g⁻¹ x))
        rw [map_mul, Module.End.mul_apply]
      rw [hv]
    _ = 0 := h'

end BMSZ.Counting.JInduction
