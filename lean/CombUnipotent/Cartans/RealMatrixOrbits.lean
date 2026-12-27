import CombUnipotent.Cartans.RealMatrixSpectrum

/-! # Decomposing paired weight lines by real conjugation -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines FormData
variable {I : Type} [LinearOrder I] (D : FormData I)

def least (i : I) := min (min i (D.partner i)) (min (D.real i) (D.grade i))

theorem least_partner (i : I) : least D (D.partner i) = least D i := by
  simp only [least,D.commute,grade_apply,D.partner_sq]
  ac_rfl

theorem least_real (i : I) : least D (D.real i) = least D i := by
  simp only [least,grade_apply,D.real_sq]
  rw [min_comm (min _ _)]

theorem least_grade (i : I) : least D (D.grade i) = least D i := by
  rw [grade_apply,least_partner,least_real]

theorem belongs (i : I) : least D i = i ∨ least D i = D.partner i ∨
    least D i = D.real i ∨ least D i = D.grade i := by
  unfold least
  grind

theorem complete (i : I) : i = least D i ∨ i = D.partner (least D i) ∨
    i = D.real (least D i) ∨ i = D.grade (least D i) := by
  rcases belongs D i with h|h|h|h
  · exact .inl h.symm
  · exact .inr (.inl (by rw [h,D.partner_sq]))
  · exact .inr (.inr (.inl (by rw [h,D.real_sq])))
  · exact .inr (.inr (.inr (by rw [h,D.grade_sq])))

theorem stable (i : I) : least D (least D i) = least D i := by
  rcases belongs D i with h|h|h|h <;>
    exact (congrArg (least D) h).trans (by simp only [least_partner,least_real,least_grade])

theorem least_nonfixed {i : I} (h : D.partner i ≠ i) : D.partner (least D i) ≠ least D i := by
  rcases belongs D i with e|e|e|e
  · rwa [e]
  · rw [e,D.partner_sq]
    exact h.symm
  · rw [e,← D.commute]
    exact D.real.injective.ne h
  · rw [e,grade_apply,D.partner_sq,← D.commute]
    exact D.real.injective.ne h.symm

/-- Keep one line from each orbit off the singletons of the partner involution. -/
abbrev Reps := {i : I // least D i = i ∧ D.partner i ≠ i}

variable [Fintype I]

/-- The independent parameters before restoring the lines of each orbit. -/
abbrev Classes (t s r a : ℕ) := Fin t ⊕ (Fin s ⊕ Fin r) ⊕ Fin a

structure Parts where
  t : ℕ
  s : ℕ
  r : ℕ
  a : ℕ
  base : Classes t s r a ≃ Reps D
  four (j : Fin t) :
    D.grade (base (inl j)).val ≠ (base (inl j)).val ∧
      D.real (base (inl j)).val ≠ (base (inl j)).val
  compact (k : Fin s ⊕ Fin r) :
    D.grade (base (inr (inl k))).val = (base (inr (inl k))).val
  sign (k : Fin s ⊕ Fin r) :
    D.sign (base (inr (inl k))).val = if k.isRight then 1 else -1
  split (u : Fin a) : D.real (base (inr (inr u))).val = (base (inr (inr u))).val

def parts : Parts D := by
  let large (i : Reps D) := D.grade i.val ≠ i.val ∧ D.real i.val ≠ i.val
  let Four := {i // large i}
  let Small := {i // ¬large i}
  let plane (i : Small) := D.grade i.val.val = i.val.val
  let Plane := {i // plane i}
  let Split := {i // ¬plane i}
  let negative (i : Plane) := D.sign i.val.val.val = -1
  let Neg := {i // negative i}
  let Pos := {i // ¬negative i}
  let p := (sumCongr (Fintype.equivFin Neg).symm (Fintype.equivFin Pos).symm).trans
    (sumCompl negative)
  let c := (sumCongr p (Fintype.equivFin Split).symm).trans (sumCompl plane)
  let b := (sumCongr (Fintype.equivFin Four).symm c).trans (sumCompl large)
  refine ⟨_,_,_,_,b,?_,?_,?_,?_⟩
  · exact fun j ↦ ((Fintype.equivFin Four).symm j).property
  · exact fun k ↦ (p k).property
  · rintro (i|i)
    · exact ((Fintype.equivFin Neg).symm i).property
    · let z := (Fintype.equivFin Pos).symm i
      exact (mul_self_eq_one_iff.mp (D.sign_sq z.val.val.val.val)).resolve_right z.property
  · intro i
    let z := (Fintype.equivFin Split).symm i
    exact Classical.byContradiction fun h ↦ z.val.property ⟨z.property,h⟩

end BMSZ.Counting.RealMatrix.Change
