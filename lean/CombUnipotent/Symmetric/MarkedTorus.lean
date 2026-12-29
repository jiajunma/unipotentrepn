import CombUnipotent.Symmetric.MarkedForm

/-!
# Real points of the type A diagonal group

In the eigenline basis a linear pair has entries z and its conjugate.
The unitary real form has the inverse conjugate on the partner line.
-/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Equiv Finset Sum SignedPerm Paired Wreath Wreath.TypeD Wreath.TypeD.Lines RealTorus
open scoped Classical ComplexConjugate

variable {n t s r : ℕ} {A : Type}

def torus (x : Marked n) (u : Bool) : Subgroup (Fin n → ℂˣ) where
  carrier := {z | x.realForm u Inv.inv (fun i ↦ (z i : ℂ))}
  one_mem' := by simp [realForm]
  mul_mem' {z y} hz hy := by
    intro i
    simp only [Pi.mul_apply, Units.val_mul, hz i, hy i, map_mul]
    cases u <;> simp [mul_comm]
  inv_mem' {z} hz := by
    intro i
    simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, hz i, map_inv₀]
    cases u <;> simp

variable {x : Marked n} {u : Bool}

def values (z : x.torus u) (i : Fin n) : ℂ := (z.val i : ℂ)

theorem values_ne (z : x.torus u) (i : Fin n) : values z i ≠ 0 := (z.val i).ne_zero

@[ext] theorem torus_ext {z y : x.torus u} (h : ∀ i, values z i = values y i) : z = y :=
  Subtype.ext (funext fun i ↦ Units.ext (h i))

theorem values_partner (z : x.torus u) (i : Fin n) :
    values z (x.partner i) = if u then (conj (values z i))⁻¹ else conj (values z i) :=
  z.property i

def latticeChar (x : Marked n) (u : Bool) (w : Fin n → ℤ) : x.torus u →* ℂ where
  toFun z := ∏ i, values z i ^ w i
  map_one' := by simp [values]
  map_mul' z y := by simp [values, mul_zpow, prod_mul_distrib]

namespace Layout

def double (v : Axes t s r A → ℂ) (j : LinesOf t s r A) : ℂ :=
  if j.2 then (v j.1)⁻¹ else v j.1

theorem double_torus {v : Axes t s r A → ℂ} (hn : ∀ j, v j ≠ 0) (h : axesForm Inv.inv v) :
    Torus (double v) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, b⟩
    cases b <;> simp [double, hn]
  · rintro ⟨⟨i, _|_⟩|(k|a), b⟩ <;> cases b <;>
      norm_num [bar, onLines_apply, realAction, complexPair, Lines.compact, double, h.1, h.2.2]
    · exact (congrArg Inv.inv (h.2.1 k)).trans (inv_inv _)
    · exact h.2.1 k

theorem eval_form (z : Diagonal t s r A) : axesForm Inv.inv (eval z) :=
  ⟨eval_pair z, fun k ↦ eq_inv_of_mul_eq_one_left (eval_compact z k), eval_split z⟩

end Layout

end BMSZ.Counting.Symmetric.Marked
