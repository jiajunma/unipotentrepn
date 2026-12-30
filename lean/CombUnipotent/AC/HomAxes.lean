import CombUnipotent.AC.HomMovement

/-! # Row and column matrices in the mixed realization -/

noncomputable section

namespace BMSZ.AC.TypeA.HomCompact

open Matrix Module
open scoped Classical

variable {N n : ℕ} (s : Fin N → Bool) (t : Fin n → Bool)

theorem row_compatible : Compatible (Equiv.prodComm (Fin n) (Fin N))
    (sameSign s t) s := by
  intro a i j hij
  change decide (s i = t a) = decide (s j = t a)
  rw [hij]

theorem col_compatible : Compatible (Equiv.refl (Fin N × Fin n)) (sameSign s t) t := by
  intro i a b hab
  change decide (s i = t a) = decide (s i = t b)
  rw [hab]

/-- On equal signs use the standard representation of the target. -/
def rows : blocks s →* Matrix (Fin N × Fin n) (Fin N × Fin n) ℂ :=
  motion (row_compatible s t) (direct s) (contragredient s) direct_blocks dual_blocks

/-- The source acts on the second index by the dual representation
on equal signs. -/
def cols : blocks t →* Matrix (Fin N × Fin n) (Fin N × Fin n) ℂ :=
  motion (col_compatible s t) (contragredient t) (direct t) dual_blocks direct_blocks

theorem axes_commute (A : Matrix (Fin N) (Fin N) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    Commute (along (Equiv.prodComm (Fin n) (Fin N)) A)
      (along (Equiv.refl (Fin N × Fin n)) B) := by
  change _ * _ = _ * _
  ext ⟨i,a⟩ ⟨j,b⟩
  have hx (i j : Fin N) (a b : Fin n) :
      along (Equiv.prodComm (Fin n) (Fin N)) A (i,a) (j,b) =
        if a = b then A i j else 0 := rfl
  have hy (i j : Fin N) (a b : Fin n) :
      along (Equiv.refl (Fin N × Fin n)) B (i,a) (j,b) =
        if i = j then B a b else 0 := rfl
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,hx,hy,ite_mul,mul_ite,
    mul_zero,zero_mul,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp [mul_comm]

theorem row_col (g : blocks s) (h : blocks t) :
    Commute (rows s t g) (cols s t h) := by
  let u := Equiv.prodComm (Fin n) (Fin N)
  let v := Equiv.refl (Fin N × Fin n)
  let σ := sameSign s t
  let A := along u (direct s g)
  let B := along u (contragredient s g)
  let C := along v (contragredient t h)
  let D := along v (direct t h)
  have ha : Respects σ A := along_blocks _ (row_compatible s t) (direct_blocks g)
  have hb : Respects σ B := along_blocks _ (row_compatible s t) (dual_blocks g)
  have hc : Respects σ C := along_blocks _ (col_compatible s t) (dual_blocks h)
  have hd : Respects σ D := along_blocks _ (col_compatible s t) (direct_blocks h)
  have e : A * C = C * A := (axes_commute _ _).eq
  have f : B * D = D * B := (axes_commute _ _).eq
  change mix σ A B * mix σ C D = mix σ C D * mix σ A B
  rw [mix_mul _ _ hc hd,mix_mul _ _ ha hb,e,f]

end BMSZ.AC.TypeA.HomCompact
