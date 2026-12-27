import CombUnipotent.Cartans.SpParameters

/-! # The ordinary and genuine component translations in (4.5) -/

noncomputable section

namespace BMSZ.Counting.CartanSp
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB
open scoped Classical

namespace ParameterFrame

variable {T A B G : Type} {m : Bool} {k : ℕ} {e : B ⊕ G ≃ Space T A k}
  (v : ParameterFrame m e)

def weight (i : A) : ℂ := v.orientation i * (v.actual i).weight

theorem weight_eq (i : A) :
    v.weight i = v.orientation i *
      (if halfOf m e v.chart (Frame.axis i) then (1:ℂ)/2 else 0) := by
  rw [halfOf_eq]
  rfl

theorem actual_change (w : Normal T A k) (i : A) :
    (w • v).actual (w.1.2.π i) = v.actual i := by
  have ho : (w • v).orientation (w.1.2.π i) = v.orientation i * w.1.2.ε i := by
    change ((includeNormal w * v.chart)⁻¹).ε ((includeNormal w).π (Frame.axis i)) = _
    rw [mul_inv_rev,mul_sign,inv_sign,inv_perm]
    simp
    rfl
  change SplitSlot.turn _ ((w • v.data).split _) = _
  have he : (w • v.data).split (w.1.2.π i) = (v.data.split i).turn (w.1.2.ε i) :=
    Split.at_image w.1.2 v.data.split i
  rw [ho,he,← SplitSlot.turn_mul (show
      (v.orientation i*w.1.2.ε i)*(v.orientation i*w.1.2.ε i) = 1 by
        rw [mul_mul_mul_comm, w.1.2.sq, mul_one]; exact (v.chart⁻¹).sq _) (w.1.2.sq _),
      mul_assoc,w.1.2.sq,mul_one]
  rfl

def step (u : Cross B G) (i : A) := (block e u).ε ((v.chart⁻¹).π (Frame.axis i))

theorem orientation_right (u : Cross B G) (i : A) :
    (u • v).orientation i = v.step u i * v.orientation i := by
  change ((v.chart * (block e u)⁻¹)⁻¹).ε (Frame.axis i) = _
  rw [mul_inv_rev,inv_inv,mul_sign]
  rfl

theorem actual_right (u : Cross B G) (i : A) :
    (u • v).actual i = (v.actual i).turn (v.step u i) := by
  unfold actual
  rw [orientation_right]
  exact SplitSlot.turn_mul ((block e u).sq _) ((v.chart⁻¹).sq _) _

def translation (u : Cross B G) (i : A) : ℤ :=
  (v.actual i).difference (v.orientation i) (v.step u i)

theorem translation_eq (u : Cross B G) (i : A) :
    (v.translation u i : ℂ) = (u • v).weight i - v.weight i := by
  unfold translation weight
  rw [orientation_right,actual_right]
  exact SplitSlot.difference_eq ((v.chart⁻¹).sq _) ((block e u).sq _) _

variable [Fintype A]

theorem character_change (w : Normal T A k) :
    Split.character (w • v).actual = cross w.1.2 (Split.character v.actual) := by
  apply MonoidHom.ext
  intro a
  rw [Split.character_apply,← Equiv.prod_comp w.1.2.π]
  simp only [actual_change]
  rfl

/-- The translation in the split slots of (4.5). No imaginary root meets these
slots. The difference of the two δ terms therefore restricts to zero here. -/
theorem formula_4_5 (u : Cross B G) (a : A → ℤˣ) :
    Split.character (u • v).actual a =
      Split.character v.actual a * ∏ i, ((a i).val : ℂ) ^ v.translation u i := by
  rw [Split.character_apply,Split.character_apply,← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ (congrArg (fun x : SplitSlot ↦ x.value (a i))
    (v.actual_right u i)).trans (SplitSlot.twist_difference _ _ _ _)

/-- Real conjugation acts through the preferred lift of the sign permutation. -/
theorem genuine_change (v : ParameterFrame true e) (w : Normal T A k) (x : Cover.group A) :
    (Cover.extend (Split.character (w • v).actual)).val x =
      (Cover.extend (Split.character v.actual)).val (Cover.relabel w.1.2 x) := by
  rw [character_change,Cover.cross_extend]

theorem genuine_4_5 (v : ParameterFrame true e) (u : Cross B G) (x : Cover.group A) :
    (Cover.extend (Split.character (u • v).actual)).val x =
      (Cover.extend (Split.character v.actual)).val x *
        ∏ i, ((Cover.project A x i).val : ℂ) ^ v.translation u i := by
  change Cover.phase A x * Split.character (u • v).actual (Cover.project A x) =
    Cover.phase A x * Split.character v.actual (Cover.project A x) * _
  rw [formula_4_5,mul_assoc]

end ParameterFrame

end BMSZ.Counting.CartanSp
