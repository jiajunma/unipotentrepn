import CombUnipotent.MYD.LinearStep
import CombUnipotent.MYD.CutSupport

/-! # Integral operators from Section 9.4

The truncation is zero outside its domain. Its linear extension agrees with
both executable filters used in Section 11.3, even with repeated summands.
-/

namespace ILS
open scoped Classical

/-- The list of surviving basis elements for (9.21)–(9.22). -/
noncomputable def cutAt (z : ℤ × ℤ) (E : ILS) : List ILS :=
  if E.contains z then [E.truncate z] else []

theorem contains_pad (E : ILS) (z : ℤ × ℤ) : E.pad.contains z ↔ E.contains z := by
  cases E with
  | nil => simp only [pad, List.nil_append, contains, Prod.ext_iff]; omega
  | cons _ _ => rfl

theorem cutAt_pad (z : ℤ × ℤ) (E : ILS) :
    cutAt z E.pad = (cutAt z E).map pad := by
  simp only [cutAt, contains_pad]
  split
  · next h =>
    cases E with
    | nil => obtain rfl : z = (0,0) := h; rfl
    | cons _ _ => rfl
  · rfl

theorem cutAt_p (u v : ℤ) (E : ILS) :
    cutAt (1,0) ((u,v) :: E) =
      if u ≥ 1 then [(u - 1,v) :: E] else [] := by
  have he : contains ((u,v) :: E) (1,0) ↔ u ≥ 1 := by simp only [contains]; omega
  simp [cutAt, he, truncate]

theorem cutAt_q (u v : ℤ) (E : ILS) :
    cutAt (0,1) ((u,v) :: E) =
      if v ≥ 1 then [(u,v - 1) :: E] else [] := by
  have he : contains ((u,v) :: E) (0,1) ↔ v ≥ 1 := by simp only [contains]; omega
  simp [cutAt, he, truncate]

end ILS

namespace ACResult
open ILS
open scoped Classical

noncomputable def linearT (j : ℤ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  linear fun E ↦ [E.charTwistCM j]

theorem realize_T (L : ACResult) (j : ℤ) :
    (L.charTwistCM j).realize = linearT j L.realize :=
  realize_row_operation (fun E ↦ E.charTwistCM j) (fun E ↦ E.charTwistCM_pad j) L

noncomputable def linearAugment (z : ℤ × ℤ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  linear fun E ↦ [ILS.augment z E]

theorem realize_augment (L : ACResult) (z : ℤ × ℤ) :
    (L.augment z).realize = linearAugment z L.realize :=
  realize_row_operation (ILS.augment z) (fun _ ↦ rfl) L

/-- The homomorphism denoted by Λ in (9.22). -/
noncomputable def linearTruncate (z : ℤ × ℤ) : MarkedCycle →ₗ[ℤ] MarkedCycle :=
  linear (cutAt z)

theorem truncate_single (z : ℤ × ℤ) (E : ILS) (c : ℤ) :
    linearTruncate z (Finsupp.single E.marked c) =
      if _ : E.contains z then Finsupp.single (E.truncate z).marked c else 0 := by
  rw [linearTruncate, linear_single (cutAt_pad z)]
  by_cases h : E.contains z <;>
    simp [h,basisImage,cutAt,realize,Finsupp.smul_single]

theorem onTerms_truncPlus (L : ACResult) : onTerms (cutAt (1,0)) L = L.truncPlus := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rcases r with ⟨c, _ | ⟨⟨u,v⟩,E⟩⟩
    · simpa [onTerms, truncPlus, cutAt, ILS.contains] using ih
    · simp only [onTerms, List.flatMap_cons, truncPlus, List.filterMap_cons, cutAt_p] at ih ⊢
      split <;> simp [ih]

theorem onTerms_truncMinus (L : ACResult) : onTerms (cutAt (0,1)) L = L.truncMinus := by
  induction L with
  | nil => rfl
  | cons r L ih =>
    rcases r with ⟨c, _ | ⟨⟨u,v⟩,E⟩⟩
    · simpa [onTerms, truncMinus, cutAt, ILS.contains] using ih
    · simp only [onTerms, List.flatMap_cons, truncMinus, List.filterMap_cons, cutAt_q] at ih ⊢
      split <;> simp [ih]

theorem realize_cut (L : ACResult) (p : Bool) :
    (L.cut p).realize = linearTruncate (if p then (1,0) else (0,1)) L.realize := by
  cases p
  · change L.truncMinus.realize = linearTruncate (0,1) L.realize
    rw [← onTerms_truncMinus, linearTruncate, realize_terms (cutAt_pad _)]
  · change L.truncPlus.realize = linearTruncate (1,0) L.realize
    rw [← onTerms_truncPlus, linearTruncate, realize_terms (cutAt_pad _)]

theorem cut_congr {L R : ACResult} (h : L.realize = R.realize) (p : Bool) :
    (L.cut p).realize = (R.cut p).realize := by
  rw [realize_cut, realize_cut, h]

end ACResult
