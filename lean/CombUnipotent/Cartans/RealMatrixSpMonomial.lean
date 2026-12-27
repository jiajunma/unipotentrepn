import CombUnipotent.Cartans.RealMatrixSpCompact

/-! # Isometric monomial transformations of a classical space -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Standard
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData
variable {I : Type}

open Lines Sum
variable {t s r : ℕ} {A : Type}

open Module.End Regular Change
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {C : ClassicalSpace V} {E : ClassicalSpace W}
  {H : Subgroup (V ≃ₗ[ℂ] V)} {N : Subgroup (W ≃ₗ[ℂ] W)}

variable {D : Data I} {e : Perm I} {c : I → ℂ}

structure Lift (D : Data I) (e : Perm I) (c : I → ℂ) : Prop where
  unit : ∀ i, c i * conj (c i) = 1
  pair : ∀ i, e (D.pair i) = D.pair (e i)
  bar : ∀ i, e (D.bar i) = D.bar (e i)
  k : ∀ i, D.k i * c (D.pair i) = conj (c i) * D.k (e i)
  j : ∀ i, D.j i * c (D.bar i) = conj (c i) * D.j (e i)

namespace Lift
variable (l : Lift D e c)

include l in
theorem nonzero (i : I) : c i ≠ 0 := left_ne_zero_of_mul_eq_one (l.unit i)

def map (l : Lift D e c) : Vec I ≃ₗ[ℂ] Vec I where
  toFun x i := c (e.symm i) * x (e.symm i)
  invFun y i := (c i)⁻¹ * y (e i)
  left_inv x := by funext i; simp [l.nonzero]
  right_inv y := by funext i; simp [l.nonzero]
  map_add' x y := by funext i; simp [mul_add]
  map_smul' a x := by funext i; simp [mul_left_comm]

theorem map_apply (x : Vec I) (i : I) : l.map x (e i) = c i * x i := by
  change c (e.symm (e i)) * x (e.symm (e i)) = _
  rw [e.symm_apply_apply]

theorem lines [DecidableEq I] : lineMap l.map e c := by
  intro i
  refine ⟨l.nonzero _,?_⟩
  funext j
  obtain ⟨k,rfl⟩ := e.surjective j
  by_cases h : k = i <;> simp [l.map_apply,letter_apply,h]

theorem J (x : Vec I) : l.map (D.J x) = D.J (l.map x) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  obtain ⟨k,rfl⟩ := D.bar.surjective j
  rw [l.map_apply,D.J_bar,l.bar,D.J_bar,l.map_apply,map_mul,← mul_assoc,← mul_assoc,
    mul_comm _ (D.j k),l.j,mul_comm (conj (c k))]

theorem K (x : Vec I) : l.map (D.K x) = D.K (l.map x) := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  obtain ⟨k,rfl⟩ := D.pair.surjective j
  rw [l.map_apply,D.K_pair,l.pair,D.K_pair,l.map_apply,map_mul,← mul_assoc,← mul_assoc,
    mul_comm _ (D.k k),l.k,mul_comm (conj (c k))]

variable [Fintype I]

theorem hermitian (x y : Vec I) : D.space.h (l.map x) (l.map y) = D.space.h x y := by
  change D.B (D.L _) (D.J _) = D.B (D.L _) (D.J _)
  rw [D.hermitian,D.hermitian,← Equiv.sum_comp e]
  apply sum_congr rfl
  intro i _
  rw [l.map_apply,l.map_apply,map_mul,mul_mul_mul_comm,l.unit,one_mul]

def iso : Isometry D.space D.space :=
  ⟨l.map,carries_B rfl l.map (by intro x; rw [D.K_eq,D.K_eq,l.K]) l.hermitian,l.J,l.hermitian⟩

theorem realMap : RealMap D D l.map := ⟨rfl,l.iso.B,l.J⟩

end Lift

end BMSZ.Counting.RealMatrix.Standard
