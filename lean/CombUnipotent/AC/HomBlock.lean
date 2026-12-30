import CombUnipotent.AC.HomUnits

/-!
# The last column and the upper left Levi subalgebra

A diagonal letter at rank n sees a half sum smaller by one half
than its counterpart at rank n+1. Add that half to the embedding.
-/

noncomputable section

namespace BMSZ.AC.TypeA

open Theory.Paper.JAMS Theory.Paper.JAMS.Quadratic UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing


open Module Theory.Paper.JAMS.Family

namespace LastBlock

variable {n : ℕ}

def cell (i j : Fin n) := generator i.castSucc j.castSucc
def up (i : Fin n) := generator i.castSucc (Fin.last n)
def down (i : Fin n) := generator (Fin.last n) i.castSucc
def corner (n : ℕ) := generator (Fin.last n) (Fin.last n)

theorem cell_law : UnitLaw (@cell n) := by
  intro i j k l
  simp only [cell,generator_bracket,Fin.castSucc_inj]

def embed (n : ℕ) : Family.linear.U n →ₐ[ℂ] Family.linear.U (n+1) :=
  unitAction _ (cell_law.half 1)

theorem embed_apply (i j : Fin n) :
    embed n (generator i j) = cell i j + halfTrace 1 i j := by
  rw [embed,unitAction_gen]

theorem embed_other {i j : Fin n} (h : i ≠ j) :
    embed n (generator i j) = cell i j := by
  rw [embed_apply,halfTrace,ite_eq_right h,add_zero]

theorem embed_diagonal (i : Fin n) :
    embed n (generator i i) = cell i i + ((1:ℂ)/2) • (1 : Family.linear.U (n+1)) := by
  rw [embed_apply,halfTrace,ite_eq_left rfl,Nat.cast_one]

theorem cell_down (i j a : Fin n) :
    cell i j * down a = down a * cell i j - if a = i then down j else 0 := by
  have h := generator_bracket i.castSucc j.castSucc (Fin.last n) a.castSucc
  simp only [ite_eq_right (Fin.castSucc_ne_last j),Fin.castSucc_inj,zero_sub] at h
  exact (sub_eq_iff_eq_add'.mp h).trans (sub_eq_add_neg _ _).symm

theorem up_cell (a i j : Fin n) :
    up a * cell i j = cell i j * up a - if j = a then up i else 0 := by
  have h := generator_bracket a.castSucc (Fin.last n) i.castSucc j.castSucc
  simp only [ite_eq_right (Fin.castSucc_ne_last i).symm,Fin.castSucc_inj,zero_sub] at h
  exact (sub_eq_iff_eq_add'.mp h).trans (sub_eq_add_neg _ _).symm

theorem corner_down (a : Fin n) :
    corner n * down a = down a + down a * corner n := by
  have h := generator_bracket (Fin.last n) (Fin.last n) (Fin.last n) a.castSucc
  rw [ite_eq_left rfl,ite_eq_right (Fin.castSucc_ne_last a),sub_zero] at h
  exact sub_eq_iff_eq_add.mp h

theorem corner_cell (i j : Fin n) : corner n * cell i j = cell i j * corner n := by
  apply sub_eq_zero.mp
  rw [corner,cell,generator_bracket,ite_eq_right (Fin.castSucc_ne_last i).symm,
    ite_eq_right (Fin.castSucc_ne_last j),sub_zero]

theorem corner_embed (x : Family.linear.U n) :
    corner n * embed n x = embed n x * corner n := by
  apply commute_units
  intro i j
  unfold Commute SemiconjBy
  rw [embed_apply,mul_add,add_mul,corner_cell,halfTrace_central]

end LastBlock

end BMSZ.AC.TypeA
