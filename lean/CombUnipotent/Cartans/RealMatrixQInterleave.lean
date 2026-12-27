import CombUnipotent.Cartans.RealMatrixOrderedFlag
import CombUnipotent.Orbit.OrientationUnique

/-! # The reversal of partners in (6.7) preserves the sign of interleaved pairs -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.QuaternionOrientation
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module FormData Lines Sum
open Orbit.Orientation (top gram anti flag_unit)
variable {n : ℕ}

open TypeDModel (slot slot_bijective)

def adjacent (p : Fin n × Bool) : Fin (2*n) :=
  ⟨2*p.1.val+p.2.toNat,by cases p with | mk i b => cases b <;> simp; omega⟩

theorem adjacent_bijective : Function.Bijective (adjacent (n := n)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨i,_|_⟩ ⟨j,_|_⟩ h <;> simp [adjacent,Fin.ext_iff] at h ⊢ <;> omega
  · simp [mul_comm]

def adjacentOrder (n : ℕ) : Fin n × Bool ≃ Fin (2*n) := Equiv.ofBijective _ adjacent_bijective
def nestedOrder (n : ℕ) : Fin n × Bool ≃ Fin (2*n) := Equiv.ofBijective _ slot_bijective

def reorder (n : ℕ) : Perm (Fin (2*n)) := (adjacentOrder n).symm.trans (nestedOrder n)

theorem reorder_apply (i : Fin n × Bool) : reorder n (adjacentOrder n i) = slot i := by
  rw [reorder,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem inversion (i j : Fin n) (b c : Bool) :
    (adjacentOrder n (j,c) < adjacentOrder n (i,b) ∧
      reorder n (adjacentOrder n (i,b)) ≤ reorder n (adjacentOrder n (j,c))) ↔
      j < i ∧ c = true := by
  rw [reorder_apply,reorder_apply]
  change (adjacent (j,c) < adjacent (i,b) ∧ _) ↔ _
  cases b <;> cases c <;> simp [adjacent,slot,Fin.lt_def,Fin.le_def,
    -Fin.val_fin_lt,-Fin.val_fin_le] <;> omega

open Equiv.Perm (signAux signAux3 signAux_eq_signAux2 finPairsLT mem_finPairsLT)

private theorem aux (f : Perm (Fin n)) (s : Multiset (Fin n)) (hs : ∀ i, i ∈ s) :
    signAux3 f hs = signAux f := by
  induction s using Quotient.inductionOn with
  | _ l => exact (signAux_eq_signAux2 l f (Equiv.refl _) (fun i _ ↦ hs i)).symm

theorem sign_formula (f : Perm (Fin n)) :
    Perm.sign f = ∏ i, ∏ j, if j < i ∧ f i ≤ f j then (-1:ℤˣ) else 1 := by
  have hs : Perm.sign f = signAux f := aux f _ mem_univ
  have hp : finPairsLT n = Finset.univ.filter (fun a : Σ _ : Fin n, Fin n ↦ a.2 < a.1) := by
    ext a
    simp [mem_finPairsLT]
  rw [hs,signAux,hp,prod_filter,Fintype.prod_sigma]
  simp only [ite_and]

theorem reorder_sign : Perm.sign (reorder n) = 1 := by
  rw [sign_formula,← Equiv.prod_comp (adjacentOrder n),Fintype.prod_prod_type]
  apply prod_eq_one
  intro i _
  rw [Fintype.prod_bool,← Equiv.prod_comp (adjacentOrder n),
    ← Equiv.prod_comp (adjacentOrder n) (fun j ↦
      if j < adjacentOrder n (i,false) ∧ reorder n (adjacentOrder n (i,false)) ≤ reorder n j then
        (-1:ℤˣ) else 1)]
  simp only [Fintype.prod_prod_type,inversion,Int.units_mul_self]

end BMSZ.Counting.RealMatrix.QuaternionOrientation
