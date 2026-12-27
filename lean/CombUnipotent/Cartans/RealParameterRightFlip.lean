import CombUnipotent.Cartans.RealMatrixPacketSignedFixed

/-! # Changing one sign on the source side of a chamber -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands.Chamber
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Roots OAI.Saxl
variable {m n : ℕ}

open RootTest
variable {t s r : ℕ} {A : Type}
  (o : Axis t s r A ≃ Fin n) (q : SignedPerm (Axis t s r A))

local notation "I" => Axis t s r A

theorem slot_injective : Function.Injective (slot (t := t) (s := s) (r := r) (A := A)) :=
  fun _ _ h ↦ finSumFinEquiv.symm.injective (Sum.inl.inj (Sum.inr.inj h))

theorem slot_iff (x : I) :
    (∃ i : Fin (s+r), slot i = x) ↔ CompactAxis x := by
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨finSumFinEquiv i, by simp [slot,plane]⟩

variable [DecidableEq A] (a : Axis t s r A)

theorem flip_before (i j : I) : before o (q * SignedPerm.flip a) i j ↔ before o q i j := by
  change o ((SignedPerm.flip a).π.symm (q.π.symm i)) <
    o ((SignedPerm.flip a).π.symm (q.π.symm j)) ↔ _
  rfl

theorem flip_unit_char (i : I) :
    sign (unitSign (q * SignedPerm.flip a) i) =
      (if q.π a = i then -1 else 1) * sign (unitSign q i) := by
  obtain ⟨j,rfl⟩ := q.π.surjective i
  have he : (q * SignedPerm.flip a).π j = q.π j := rfl
  rw [← he,sign_image,he,sign_image,mul_sign]
  by_cases h : a = j
  · simp [SignedPerm.flip,h]
  · simp [SignedPerm.flip,h,Ne.symm h]

theorem flip_long : longProduct o (q * SignedPerm.flip a) = longProduct o q := by
  rw [long_eq,long_eq]
  have h : ranked o (q * SignedPerm.flip a) = ranked o q := by
    ext i
    rfl
  rw [h]

theorem flip_axis :
    axisProduct (q * SignedPerm.flip a) =
      (if CompactAxis (q.π a) then -1 else 1) * axisProduct q := by
  unfold axisProduct
  simp_rw [flip_unit_char]
  rw [prod_mul_distrib, prod_ite_one _ _ (fun i _ j _ hi hj ↦
    slot_injective (hi.symm.trans hj))]
  simp only [mem_univ,true_and,eq_comm (a := q.π a),slot_iff]

def endAxis := (o a).val + 1 = n

theorem flip_early {i j : I} (h : endAxis o a) (hi : before o q i j) :
    sign (unitSign (q * SignedPerm.flip a) i) = sign (unitSign q i) := by
  have hn : q.π a ≠ i := by
    intro he
    subst i
    rw [before,symm_apply_apply] at hi
    unfold endAxis at h
    omega
  rw [flip_unit_char, ite_eq_right hn,one_mul]

theorem flip_pair (h : endAxis o a) :
    pairProduct o (q * SignedPerm.flip a) = pairProduct o q := by
  apply prod_congr rfl
  intro i _
  simp only [paired,direction,flip_before,↓reduceIte]
  split
  · next he => exact flip_early o q a h he
  · next he =>
    apply flip_early o q a h
    exact lt_of_le_of_ne (le_of_not_gt he)
      ((o.injective.ne (q.π.symm.injective.ne (by simp))))

theorem flip_orientation (h : endAxis o a) :
    orientation o (q * SignedPerm.flip a) true =
      (if CompactAxis (q.π a) then -1 else 1) * orientation o q true := by
  rw [orientation,orientation,flip_long,flip_pair o q a h,flip_axis]
  simp only [↓reduceIte]
  ring

theorem axis_comparison (h : endAxis o a) :
    (-1 : ℂ) ^ changes o (q * SignedPerm.flip a) q true =
      if Short (RootTest.conjugation _ _ _ _) (-1) (q.π a) then -1 else 1 := by
  rw [changes_eq,flip_orientation o q a h,mul_assoc,orientation_sq,mul_one]
  simp only [imaginary_short]

end BMSZ.Counting.CartanB.Langlands.Chamber
