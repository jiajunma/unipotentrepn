import CombUnipotent.Theory.JAMSMonomialExpansion
import CombUnipotent.Theory.JAMSMonomialExpansionProofs
import CombUnipotent.Theory.JAMSMonomialExpansionIdentities
import CombUnipotent.Theory.JAMSQuadratic
import CombUnipotent.Theory.JAMSGenerators

/-!
# Matrix units on the two sides of the unitary Hom oscillator

Use the linear family of the paper in both dimensions. The extension
argument works in the Weyl subalgebra as well as in endomorphisms.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

open Theory.Paper.JAMS.Minimal

variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]

/-- Extend prescribed values on the matrix units. -/
def expandUnits (q : Fin n → Fin n → A) : Family.linear.Lie n →ₗ[ℂ] A where
  toFun x := ∑ i, ∑ j, x.val i j • q i j
  map_add' x y := entry_linear_add q x.val y.val
  map_smul' c x := entry_linear_smul q x.val c

theorem expand_entry (q : Fin n → Fin n → A) (i j : Fin n) :
    expandUnits q (entry i j) = q i j :=
  entry_linear_single q i j

/-- The bracket of the actual matrix units in the chosen target algebra. -/
def UnitLaw (q : Fin n → Fin n → A) : Prop :=
  ∀ i j k l, q i j * q k l - q k l * q i j =
    (if j = k then q i l else 0) - (if l = i then q k j else 0)

theorem UnitLaw.lie {q : Fin n → Fin n → A} (h : UnitLaw q)
    (x y : Family.linear.Lie n) :
    expandUnits q ⁅x,y⁆ = ⁅expandUnits q x,expandUnits q y⁆ := by
  have he (i j k l : Fin n) :
      expandUnits q ⁅entry i j,entry k l⁆ =
        ⁅expandUnits q (entry i j),expandUnits q (entry k l)⁆ := by
    rw [entry_bracket,map_sub,expand_entry,expand_entry]
    change _ = q i j * q k l - q k l * q i j
    rw [h i j k l]
    split_ifs <;> simp only [map_zero,expand_entry]
  have hm := bracket_on_expansions (L := Family.linear.Lie n) (M := A)
    (expandUnits q) entry he (fun i j ↦ x.val i j) (fun i j ↦ y.val i j)
  rw [lie_expansion,lie_expansion] at hm
  exact hm

def unitAction (q : Fin n → Fin n → A) (h : UnitLaw q) :
    Family.linear.U n →ₐ[ℂ] A :=
  UniversalEnvelopingAlgebra.lift ℂ
    ({ expandUnits q with map_lie' := fun {x y} ↦ h.lie x y } :
      Family.linear.Lie n →ₗ⁅ℂ⁆ A)

theorem unitAction_gen (q : Fin n → Fin n → A) (h : UnitLaw q) (i j : Fin n) :
    unitAction q h (generator i j) = q i j := by
  rw [unitAction,generator,lift_ι_apply]
  exact expand_entry q i j

theorem matrix_induction {P : Family.linear.U n → Prop} (u : Family.linear.U n)
    (gen : ∀ i j : Fin n, P (generator i j))
    (scalar : ∀ c : ℂ, P (algebraMap ℂ _ c))
    (add : ∀ x y, P x → P y → P (x+y))
    (mul : ∀ x y, P x → P y → P (x*y)) : P u := by
  let S : Set (Family.linear.U n) := {x | ∃ i j : Fin n, x = generator i j}
  have ht : Algebra.adjoin ℂ S = ⊤ := by
    apply top_unique
    rw [← Family.generators .linear n]
    apply Algebra.adjoin_le
    rintro _ ⟨x,rfl⟩
    rw [← lie_expansion x]
    simp only [map_sum,map_smul]
    apply Subalgebra.sum_mem
    intro i _
    apply Subalgebra.sum_mem
    intro j _
    exact (Algebra.adjoin ℂ S).smul_mem (Algebra.subset_adjoin
      (show generator i j ∈ S from ⟨i,j,rfl⟩)) _
  have hu : u ∈ Algebra.adjoin ℂ S := ht.ge trivial
  induction hu using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨i,j,rfl⟩ := hx; exact gen i j
  | algebraMap c => exact scalar c
  | add x y _ _ hx hy => exact add x y hx hy
  | mul x y _ _ hx hy => exact mul x y hx hy

theorem matrix_ext {a b : Family.linear.U n →ₐ[ℂ] A}
    (h : ∀ i j : Fin n, a (generator i j) = b (generator i j)) : a = b := by
  apply AlgHom.ext
  intro u
  induction u using matrix_induction with
  | gen i j => exact h i j
  | scalar c => rw [AlgHom.commutes,AlgHom.commutes]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy]

theorem commute_units (a : Family.linear.U n →ₐ[ℂ] A) (x : A)
    (h : ∀ i j : Fin n, Commute x (a (generator i j))) (u : Family.linear.U n) :
    Commute x (a u) := by
  induction u using matrix_induction with
  | gen i j => exact h i j
  | scalar c => rw [AlgHom.commutes]; exact (Algebra.commutes c x).symm
  | add u v hu hv => rw [map_add]; exact hu.add_right hv
  | mul u v hu hv => rw [map_mul]; exact hu.mul_right hv

end BMSZ.AC.TypeA
