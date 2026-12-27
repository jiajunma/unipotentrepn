import CombUnipotent.Cartans.RealParameterSigns

/-! # Reading the positive imaginary pair roots from the transported chamber -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands.Chamber
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum
variable {I : Type} {n : ℕ} (o : I ≃ Fin n) (q : SignedPerm I)

/-- Relative order of the two source letters in the fixed positive system. -/
def before (i j : I) : Prop := o (q.π.symm i) < o (q.π.symm j)

/-- Orientation of the sum root in the transported positive system.
For the difference root reverse the contribution of the second letter. -/
def direction (plus : Bool) (i j : I) : ℤˣ :=
  if before o q i j then unitSign q i else if plus then unitSign q j else -unitSign q j

theorem before_product (g : SignedPerm I) (i j : I) :
    before o (g*q) (g.π i) (g.π j) ↔ before o q i j := by
  change o (q.π.symm (g.π.symm (g.π i))) < o (q.π.symm (g.π.symm (g.π j))) ↔ _
  rw [symm_apply_apply,symm_apply_apply]
  rfl

theorem swap_direction {i j : I} (h : i ≠ j) :
    direction o q true i j = direction o q true j i := by
  have he := (o.injective.ne (q.π.symm.injective.ne h))
  rcases lt_or_gt_of_ne he with hl|hl <;>
    simp [direction,before,hl,hl.not_gt]

theorem direction_left (g : SignedPerm I) (i j : I) (h : g.ε i = g.ε j) :
    direction o (g*q) true (g.π i) (g.π j) =
      unitSign g (g.π i) * direction o q true i j := by
  have he : unitSign g (g.π i) = unitSign g (g.π j) := by
    apply Units.ext
    apply Int.cast_injective (α := ℂ)
    simp [unitSign_val,h]
  simp only [direction,before_product,product_sign,ite_true,he]
  split <;> rfl

/-- The two long compact-axis roots have total coefficient zero at
the later source letter. -/
def two (i j : I) : ℤ := (direction o q true i j).val + (direction o q false i j).val

theorem two_eq (i j : I) :
    two o q i j = if before o q i j then 2 * (unitSign q i).val else 0 := by
  by_cases h : before o q i j <;> simp [two,direction,h,two_mul]

theorem two_left (g : SignedPerm I) (i j : I) :
    two o (g*q) (g.π i) (g.π j) = (unitSign g (g.π i)).val * two o q i j := by
  rw [two_eq,two_eq,before_product,product_sign,Units.val_mul]
  split <;> ring

variable {t s r : ℕ} {A : Type}
  (p : Axis t s r A ≃ Fin n) (f : SignedPerm (Axis t s r A))

def paired (j : Fin t) :=
  direction p f true (inl (j,false)) (inl (j,true))

theorem paired_eq (x : Doubled (Fin t)) :
    paired p f x.1 = direction p f true (inl x) (inl (Paired.swap _ x)) := by
  rcases x with ⟨j,_|_⟩
  · rfl
  · exact swap_direction p f (by simp)

theorem swap_image (g : H I) (x : Doubled I) :
    Paired.swap _ (g.val.π x) = g.val.π (Paired.swap _ x) := by
  refine Prod.ext ?_ ?_
  · rw [Paired.swap_apply,pair_index,pair_index]
    rfl
  · rcases x with ⟨j,_|_⟩
    · exact (other_bit g j).symm
    · change (!((g.val.π (j,true)).2)) = (g.val.π (j,false)).2
      rw [other_bit,Bool.not_not]

theorem paired_left (g : N t s r A) (x : Doubled (Fin t)) :
    paired p (realIncl g * f) (g.1.1.1.val.π x).1 =
      unitSign (realIncl g) ((realIncl g).π (inl x)) * paired p f x.1 := by
  rw [paired_eq,paired_eq,swap_image]
  refine direction_left p f (realIncl g) (inl x) (inl (Paired.swap _ x)) ?_
  exact ((mem_H.mp g.1.1.1.property).2 x).trans
    ((mem_H.mp g.1.1.1.property).2 (Paired.swap _ x)).symm

end BMSZ.Counting.CartanB.Langlands.Chamber
