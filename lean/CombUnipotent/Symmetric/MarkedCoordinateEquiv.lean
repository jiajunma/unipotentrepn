import CombUnipotent.Symmetric.MarkedTorus

/-! # Comparison with the real diagonal torus and its integral characters -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Layout
open Equiv Finset Sum Wreath.TypeD.Lines RealTorus
open scoped Classical ComplexConjugate

variable {n t s r : ℕ} {A : Type} {x : Marked n} {u : Bool} (e : x.Layout u t s r A)

def toTorus (z : Diagonal t s r A) : x.torus u :=
  ⟨fun i ↦ Units.mk0 (e.onLetters Inv.inv (eval z) i) (by
    unfold onLetters toggle
    split
    · exact inv_ne_zero (eval_ne _ _)
    · exact eval_ne _ _), by
    change x.realForm u Inv.inv (e.onLetters Inv.inv (eval z))
    rw [e.form_iff Inv.inv inv_inv (map_inv₀ _), e.onAxes_onLetters Inv.inv inv_inv]
    exact eval_form z⟩

def ofTorus (z : x.torus u) : Diagonal t s r A :=
  ⟨double (e.onAxes Inv.inv (values z)), double_torus (by
    intro i
    unfold onAxes toggle
    split
    · exact inv_ne_zero (values_ne _ _)
    · exact values_ne _ _) ((e.form_iff Inv.inv inv_inv (map_inv₀ _) _).mp z.property)⟩

theorem toTorus_apply (z : Diagonal t s r A) (j : Axes t s r A) :
    values (e.toTorus z) (e.letter j) = toggle Inv.inv (dual u j) (eval z j) :=
  e.onLetters_apply _ _ _

theorem ofTorus_apply (z : x.torus u) :
    eval (e.ofTorus z) = e.onAxes Inv.inv (values z) := rfl

def coordinateEquiv : Diagonal t s r A ≃* x.torus u where
  toFun := e.toTorus
  invFun := e.ofTorus
  left_inv z := diagonal_ext (congrFun (e.onAxes_onLetters Inv.inv inv_inv (eval z)))
  right_inv z := torus_ext (congrFun (e.onLetters_onAxes Inv.inv inv_inv (values z)))
  map_mul' z y := by
    apply torus_ext
    intro i
    obtain ⟨j, rfl⟩ := e.letter.surjective i
    change values (e.toTorus (z * y)) _ =
      values (e.toTorus z) (e.letter j) * values (e.toTorus y) (e.letter j)
    rw [toTorus_apply, toTorus_apply, toTorus_apply, eval_mul]
    cases dual u j <;> simp [toggle, mul_comm]

theorem coordinate_apply (z : Diagonal t s r A) (j : Axes t s r A) :
    values (e.coordinateEquiv z) (e.letter j) = toggle Inv.inv (dual u j) (eval z j) :=
  e.toTorus_apply z j

theorem algebraic_eq [Fintype A] (w : Fin n → ℤ) :
    algebraic (e.weight w) = (x.latticeChar u w).comp e.coordinateEquiv.toMonoidHom := by
  apply MonoidHom.ext
  intro z
  change (∏ j, eval z j ^ e.weight w j) = ∏ i, values (e.coordinateEquiv z) i ^ w i
  rw [← e.letter.prod_comp (fun i ↦ values (e.coordinateEquiv z) i ^ w i)]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [coordinate_apply, weight_apply]
  cases dual u j <;> simp [toggle, changeSign, inv_zpow]

end BMSZ.Counting.Symmetric.Marked.Layout
