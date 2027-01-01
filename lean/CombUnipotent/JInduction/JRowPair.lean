import CombUnipotent.JInduction.JRowModel

noncomputable section

namespace BMSZ.Counting.JInduction

open Representation Module
open scoped Classical MonoidAlgebra

variable {G H ι U V Z : Type} [Group G] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

/-- Multiplying two rank-one maps with normalized middle pairing. -/
theorem row_pair_product (p : Z →ₗ[ℂ] ℂ) (l : Z →ₗ[ℂ] ℂ) (v : Z) (w : Z) (hl : l v = 1) :
    (l.smulRight w).comp (p.smulRight v) = p.smulRight w := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.smulRight_apply]
  have h : l (p x • v) = p x := by
    simp only [map_smul, hl, smul_eq_mul, mul_one]
  rw [h]

end BMSZ.Counting.JInduction
