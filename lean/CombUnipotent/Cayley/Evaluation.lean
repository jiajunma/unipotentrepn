import CombUnipotent.Cayley.Intertwiners

/-! # Intertwiners into a standard string and the three tensor identities -/

noncomputable section

namespace BMSZ.Cayley
open Module LinearMap Module.End Orbit ClassicalSpace Complex
open scoped Classical ComplexConjugate

namespace St
open StringSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {C : ClassicalSpace V} {n : ℕ}

/-- Evaluation of a multiplicity vector x on a divided power polynomial u. -/
def pure (n : ℕ) (x : V) : Std n →ₗ[ℂ] (Fin (n+1) → V) where
  toFun u i := u i • x
  map_add' u v := funext fun i ↦ add_smul (u i) (v i) x
  map_smul' c u := funext fun i ↦ mul_smul c (u i) x

theorem pure_apply (x : V) (u : Std n) (i) : pure n x u i = u i • x := rfl

theorem pure_bin (x : V) (j : Fin (n+1)) : pure n x (bin j) = slot j x := by
  ext k
  by_cases h : k = j <;> simp [pure_apply,bin_apply,slot,h]

theorem pure_H (x : V) (u : Std n) : neutral n (pure n x u) = pure n x (neutral n u) := by
  ext i
  rw [neutral_apply,pure_apply,pure_apply,neutral_apply,smul_smul,smul_eq_mul]

theorem pure_E (x : V) (u : Std n) : shift n (pure n x u) = pure n x (shift n u) := by
  ext i
  cases i using Fin.lastCases <;> simp [pure_apply]

theorem pure_F (x : V) (u : Std n) : lowering n (pure n x u) = pure n x (lowering n u) := by
  ext i
  cases i using Fin.cases <;> simp [pure_apply,smul_smul]

def string (C : ClassicalSpace V) (n : ℕ) : V ≃ₗ[ℂ] Mult (Block.standard C n) n where
  toFun x := ⟨pure n x,(mem_iff _).mpr ⟨pure_H x,pure_E x,pure_F x⟩⟩
  invFun f := highest (Block.standard C n) n f 0
  left_inv x := by
    change pure n x (bin 0) 0 = x
    rw [pure_bin]
    simp [slot]
  right_inv f := by
    apply highest_injective
    change pure n (highest (Block.standard C n) n f 0) (bin 0) = _
    rw [pure_bin]
    exact (shift_kernel (killed f)).symm
  map_add' x y := Subtype.ext (LinearMap.ext fun u ↦ funext fun j ↦ smul_add (u j) x y)
  map_smul' c x := Subtype.ext (LinearMap.ext fun u ↦ funext fun j ↦ smul_comm (u j) c x)

theorem pure_real (x : V) (u : Std n) :
    (Block.metric C n).J (pure n x u) = pure n (C.J x) ((space n).J u) := by
  ext i
  change C.J (u i • x) = conj (u i) • C.J x
  rw [map_smulₛₗ]

theorem pure_cartan (x : V) (u : Std n) :
    (Block.metric C n).L (pure n x u) = pure n (C.L x) ((space n).L u) := by
  ext i
  change Block.coef i • C.L (u i.rev • x) = (Block.coef i * u i.rev) • C.L x
  rw [map_smul,smul_smul]

theorem pure_form (x y : V) (u v : Std n) :
    (Block.metric C n).B (pure n x u) (pure n y v) = C.B x y * (space n).B u v := by
  change pairing C n (pure n x u) (pure n y v) = _
  rw [pairing_apply,B_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pure_apply,pure_apply,LinearMap.BilinForm.smul_left,LinearMap.BilinForm.smul_right]
  ring

end St

end BMSZ.Cayley
