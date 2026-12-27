import CombUnipotent.Cartans.BFrames

/-! # The split-component translation in the moving coordinates of Counting (4.5) -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

open Sum

variable {T A S R B G : Type}

namespace SplitSlot

/-- The two possible signs of the integer translation have identical values
on the split component group. -/
def difference (z w : ℂ) (x : SplitSlot) : ℤ :=
  if x.half ∧ w = -1 then (if z = -1 then 1 else -1) else 0

theorem difference_eq {z w : ℂ} (hz : z*z = 1) (hw : w*w = 1) (x : SplitSlot) :
    (difference z w x : ℂ) = w*z*x.weight - z*x.weight := by
  rcases mul_self_eq_one_iff.mp hz with rfl|rfl <;>
    rcases mul_self_eq_one_iff.mp hw with rfl|rfl <;>
    cases x with | mk l b => cases l <;> norm_num [difference,weight]

theorem twist_difference (z w : ℂ) (x : SplitSlot) (a : ℤˣ) :
    (turn w x).value a = x.value a * (a.val : ℂ)^difference z w x := by
  rw [twist]
  congr 1
  rcases Int.units_eq_one_or a with rfl|rfl <;>
    by_cases h : x.half ∧ w = -1 <;> by_cases k : z = -1 <;> norm_num [difference,shift,h,k]

end SplitSlot

namespace Frame
variable {e : B ⊕ G ≃ Axes T A S R} (v : Frame e)

def axis (i : A) : Axes T A S R := inr (inr i)

def orientation (i : A) := (v.chart⁻¹).ε (axis i)

/-- The actual component at the weight ν of §8.2; the assignment has removed
the sign of the chosen coordinate frame. -/
def actual : Split A :=
  fun i ↦ (v.data.split i).turn (v.orientation i)

def weight (i : A) : ℂ := v.orientation i * (v.actual i).weight

theorem weight_eq (i : A) :
    v.weight i = v.orientation i *
      (if (e.symm ((v.chart⁻¹).π (axis i))).isRight then (1:ℂ)/2 else 0) := by
  have he := v.compatible (e.symm ((v.chart⁻¹).π (axis i)))
  rw [apply_symm_apply,inv_perm] at he
  simp at he
  rw [inv_perm]
  simp only [Perm.inv_def,← he]
  rfl

theorem actual_change (w : RealWeyl T A S R) (i : A) :
    (w • v).actual (w.1.1.2.π i) = v.actual i := by
  have ho : (w • v).orientation (w.1.1.2.π i) = v.orientation i * w.1.1.2.ε i := by
    change ((realIncl w * v.chart)⁻¹).ε ((realIncl w).π (axis i)) = _
    rw [mul_inv_rev,mul_sign,inv_sign,inv_perm]
    simp
    rfl
  change SplitSlot.turn _ ((w • v.data).split _) = _
  rw [ho,Assignment.split_image,← SplitSlot.turn_mul (show
      (v.orientation i*w.1.1.2.ε i)*(v.orientation i*w.1.1.2.ε i) = 1 by
        rw [mul_mul_mul_comm, w.1.1.2.sq, mul_one]; exact (v.chart⁻¹).sq _) (w.1.1.2.sq _),
      mul_assoc,w.1.1.2.sq,mul_one]
  rfl

def step (u : IntegralWeyl B G) (i : A) := (block e u).ε ((v.chart⁻¹).π (axis i))

theorem orientation_right (u : IntegralWeyl B G) (i : A) :
    (u • v).orientation i = v.step u i * v.orientation i := by
  change ((v.chart * (block e u)⁻¹)⁻¹).ε (axis i) = _
  rw [mul_inv_rev,inv_inv,mul_sign]
  rfl

theorem actual_right (u : IntegralWeyl B G) (i : A) :
    (u • v).actual i = (v.actual i).turn (v.step u i) := by
  unfold actual
  rw [orientation_right]
  exact SplitSlot.turn_mul ((block e u).sq _) ((v.chart⁻¹).sq _) _

def translation (u : IntegralWeyl B G) (i : A) : ℤ :=
  (v.actual i).difference (v.orientation i) (v.step u i)

theorem translation_eq (u : IntegralWeyl B G) (i : A) :
    (v.translation u i : ℂ) = (u • v).weight i - v.weight i := by
  unfold translation weight
  rw [orientation_right,actual_right]
  exact SplitSlot.difference_eq ((v.chart⁻¹).sq _) ((block e u).sq _) _

variable [Fintype A]

theorem character_change (w : RealWeyl T A S R) :
    Split.character (w • v).actual = cross w.1.1.2 (Split.character v.actual) := by
  apply MonoidHom.ext
  intro a
  rw [Split.character_apply,← Equiv.prod_comp w.1.1.2.π]
  simp only [actual_change]
  rfl

/-- The translation in the split slots of (4.5). No imaginary root meets these
slots. The difference of the two δ terms therefore restricts to zero here. -/
theorem formula_4_5 (u : IntegralWeyl B G) (a : A → ℤˣ) :
    Split.character (u • v).actual a =
      Split.character v.actual a * ∏ i, ((a i).val : ℂ) ^ v.translation u i := by
  rw [Split.character_apply,Split.character_apply,← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ (congrArg (fun x : SplitSlot ↦ x.value (a i))
    (v.actual_right u i)).trans (SplitSlot.twist_difference _ _ _ _)

end Frame

end BMSZ.Counting.CartanB
