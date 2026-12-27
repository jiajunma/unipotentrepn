import CombUnipotent.Cartans.RealMatrixSpTensor

/-! # Nonzero rank-two generators and their weights -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard.Data
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData LinearMap.BilinForm
variable {I : Type} (D : Data I) [Fintype I]

variable [DecidableEq I]
open Regular Change

def generator (i j : I) := D.tensor (letter i) (letter j)

theorem generator_ne {i j : I} (h : i ≠ j ∨ D.ε = -1) : D.generator i j ≠ 0 := by
  intro he
  have hx := congrArg (fun f : Module.End ℂ (Vec I) ↦ f (letter (D.pair i)) j) he
  have hd := left_ne_zero_of_mul_eq_one D.d_sq
  have hk := left_ne_zero_of_mul_eq_one (D.k_sq i)
  by_cases hij : i = j
  · subst j
    simp [generator,tensor_apply,D.B_letter,letter_apply,h.resolve_left (not_not.mpr rfl),
      sub_neg_eq_add,← two_mul,hd,hk] at hx
  · simp [generator,tensor_apply,D.B_letter,letter_apply,Ne.symm hij,hd,hk] at hx

theorem generator_mem (i j : I) : D.generator i j ∈ D.space.g := D.tensor_mem _ _

theorem generator_weight (g : Vec I ≃ₗ[ℂ] Vec I) (hg : g ∈ D.space.realGroup)
    {z : Vec I} (hz : ∀ x, g x = scales z x) (i j : I) (x : Vec I) :
    g (D.generator i j x) = (z i * z j) • D.generator i j (g x) := by
  have hb : ∀ u v, D.B (g u) (g v) = D.B u v := hg.1
  have he : g (D.generator i j x) = D.tensor (g (letter i)) (g (letter j)) (g x) := by
    rw [generator,tensor_apply,tensor_apply,hb,hb,map_sub]
    simp only [map_smul]
  rw [he,hz (letter i),hz (letter j),letter_scale,letter_scale,D.tensor_smul]
  rfl

theorem compact_iff {i j : I} :
    D.generator i j ∈ D.space.k ↔ D.space.theta (D.generator i j) = D.generator i j := by
  rw [ClassicalSpace.mem_k,and_iff_right (D.generator_mem _ _)]

theorem noncompact_iff {i j : I} :
    D.generator i j ∈ D.space.p ↔ D.space.theta (D.generator i j) = -D.generator i j := by
  rw [ClassicalSpace.mem_p,and_iff_right (D.generator_mem _ _)]

theorem classify {i j : I} (hn : i ≠ j ∨ D.ε = -1) :
    D.generator i j ∈ D.space.k → D.generator i j ∈ D.space.p → False := by
  rw [compact_iff,noncompact_iff]
  intro hk hp
  apply D.generator_ne hn
  apply LinearMap.ext
  intro x
  funext k
  exact neg_eq_self.mp (congrArg (fun f : Module.End ℂ (Vec I) ↦ f x k) (hp.symm.trans hk))

end BMSZ.Counting.RealMatrix.Standard.Data
