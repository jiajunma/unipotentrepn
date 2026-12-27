import CombUnipotent.Theory.FineVoganFlag

/-! # The full order of the isotropic flag and its dual -/

noncomputable section

namespace BMSZ.Theory.PrincipalFlag
open GoodUnitary (Slots)
open FineMatrix (Frame Model)
open FineRefine (minimal inclusion factors)
open SplitVogan (Torus Character)
open ClassicalSpace (Coord)
open scoped Classical Matrix

variable {b : DualPart} {r : ℕ}

def slot (i : Slots b) : ℕ ×ₗ ℕ := toLex (i.1.val,i.2.val)

theorem slot_injective : Function.Injective (slot (b := b)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  obtain ⟨hi,hj⟩ := Prod.mk.inj (toLex.injective he)
  obtain rfl := Fin.ext hi
  exact congrArg (Sigma.mk i) (Fin.ext hj)

/-- First the isotropic slots in the inducing order, then the residual
space, finally the dual isotropic slots in reverse order. -/
def Index (b : DualPart) (r : ℕ) := Slots b ⊕ (Fin r ⊕ Slots b)

instance finiteIndex : Fintype (Index b r) := inferInstanceAs (Fintype (Slots b ⊕ (Fin r ⊕ Slots b)))

def left (i : Slots b) : Index b r := Sum.inl i
def middle (j : Fin r) : Index b r := Sum.inr (Sum.inl j)
def right (i : Slots b) : Index b r := Sum.inr (Sum.inr i)

def index : Index b r → (ℕ ×ₗ ℕ) ⊕ₗ Fin r ⊕ₗ (ℕ ×ₗ ℕ)ᵒᵈ :=
  Sum.elim (fun i ↦ toLex (Sum.inl (slot i)))
    (Sum.elim (fun j ↦ toLex (Sum.inr (toLex (Sum.inl j))))
      (fun i ↦ toLex (Sum.inr (toLex (Sum.inr (OrderDual.toDual (slot i)))))))

theorem index_injective : Function.Injective (index (b:=b) (r:=r)) := by
  rintro (i|j|k) (x|y|z) he <;>
    simp [index,slot_injective.eq_iff] at he <;> rw [he]

instance orderIndex : LinearOrder (Index b r) := LinearOrder.lift' index index_injective

theorem left_lt {i j : Slots b} : left (r:=r) i < left j ↔ slot i < slot j :=
  Sum.Lex.inl_lt_inl_iff

theorem right_lt {i j : Slots b} : right (r:=r) i < right j ↔ slot j < slot i :=
  Sum.Lex.inr_lt_inr_iff.trans Sum.Lex.inr_lt_inr_iff

theorem left_middle (i : Slots b) (j : Fin r) : left i < middle j := Sum.Lex.inl_lt_inr _ _

theorem middle_right (j : Fin r) (i : Slots b) : middle j < right i :=
  Sum.Lex.inr_lt_inr_iff.mpr (Sum.Lex.inl_lt_inr _ _)

theorem left_right (i k : Slots b) : left (r:=r) i < right k := Sum.Lex.inl_lt_inr _ _

theorem product (f : Index b r → ℂ) :
    ∏ x, f x = (∏ i, f (left i)) * ((∏ j, f (middle j)) * ∏ i, f (right i)) := by
  exact (Fintype.prod_sum_type f).trans
    (congrArg (_ * ·) (Fintype.prod_sum_type (fun y ↦ f (Sum.inr y))))

end BMSZ.Theory.PrincipalFlag
