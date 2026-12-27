import CombUnipotent.Cartans.RealMatrixWeight
import CombUnipotent.Cartans.RealParameterBDelta

/-! # Compact and noncompact imaginary roots in the orthogonal model -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Imaginary
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines RealTorus FormData CartanB.Langlands.Chamber

theorem grade_test {I : Type} [DecidableEq I] [Fintype I] (D : FormData I)
    {i j : I} {u v : Bool} (hn : i ≠ j) (hi : D.grade i = i) (hj : D.grade j = j)
    (hsi : D.sign i = if u then 1 else -1) (hsj : D.sign j = if v then 1 else -1) :
    (D.root i j ∈ D.space.k ↔ u = v) ∧ (D.root i j ∈ D.space.p ↔ u ≠ v) := by
  by_cases h : u = v
  · have hk : D.root i j ∈ D.space.k := by
      apply D.compact_of_grade hi hj
      rw [hsi,hsj,h]
      cases v <;> simp
    have hp := (D.classify hn (.inl hk)).mp hk
    simp [h,hk,hp]
  · have hp : D.root i j ∈ D.space.p := by
      apply D.noncompact_of_grade hi hj
      rw [hsi,hsj]
      cases u <;> cases v <;> simp_all
    have hk : D.root i j ∉ D.space.k := fun h' ↦ (D.classify hn (.inr hp)).mp h' hp
    simp [h,hk,hp]

variable {t s r : ℕ} {A : Type}

def circle (k : Plane s r) (b : Bool) : LinesOf t s r A := (plane k,b)
def member (j : Fin t) (a b : Bool) : LinesOf t s r A := (inl (j,a),b)

theorem fixed (k : Plane s r) (b : Bool) :
    (paired t s r A).grade (circle k b) = circle k b :=
  (paired_fixed _).mpr rfl

theorem colour (k : Plane s r) (b : Bool) :
    (paired t s r A).sign (circle k b) = if k.isRight then 1 else -1 := by
  rw [FormData.sign,show (paired t s r A).b _ = 1 from rfl,one_mul]
  rfl

theorem exchange (j : Fin t) (b : Bool) :
    (paired t s r A).grade (member j false b) = member j true b := by
  change Paired.swap _ (bar _ _ _ _ _) = _
  cases b <;> norm_num [member,bar,onLines_apply,realAction,complexPair]

variable [DecidableEq A] [Fintype A]
attribute [local instance] oddDecidable

theorem long_even (k l : Plane s r) (b c : Bool) (hn : k ≠ l) :
    ((paired t s r A).root (circle k b) (circle l c) ∈ (paired t s r A).space.k ↔
      k.isRight = l.isRight) ∧
    ((paired t s r A).root (circle k b) (circle l c) ∈ (paired t s r A).space.p ↔
      k.isRight ≠ l.isRight) :=
  grade_test _ (by simp [circle,plane,hn]) (fixed k b) (fixed l c) (colour k b) (colour l c)

theorem pair_even (j : Fin t) (b : Bool) :
    (paired t s r A).root (member j false b) (member j true b) ∈ (paired t s r A).space.p :=
  noncompact_of_swap _ (exchange j b)

variable (pos : Bool)

/-- The short root uses the unpaired real line. -/
theorem short (k : Plane s r) (b : Bool) :
    ((odd t s r A pos).root (inl (circle k b)) (inr ()) ∈ (odd t s r A pos).space.k ↔
      k.isRight = pos) ∧
    ((odd t s r A pos).root (inl (circle k b)) (inr ()) ∈ (odd t s r A pos).space.p ↔
      k.isRight ≠ pos) := by
  refine grade_test (odd t s r A pos) (by simp) (congrArg inl (fixed k b)) rfl (colour k b) ?_
  exact mul_one _

theorem long (k l : Plane s r) (b c : Bool) (hn : k ≠ l) :
    ((odd t s r A pos).root (inl (circle k b)) (inl (circle l c)) ∈
      (odd t s r A pos).space.k ↔ k.isRight = l.isRight) ∧
    ((odd t s r A pos).root (inl (circle k b)) (inl (circle l c)) ∈
      (odd t s r A pos).space.p ↔ k.isRight ≠ l.isRight) :=
  grade_test _ (by simp [circle,plane,hn]) (congrArg inl (fixed k b))
    (congrArg inl (fixed l c)) (colour k b) (colour l c)

theorem pair (j : Fin t) (b : Bool) :
    (odd t s r A pos).root (inl (member j false b)) (inl (member j true b)) ∈
      (odd t s r A pos).space.p :=
  noncompact_of_swap _ (congrArg inl (exchange j b))

theorem weight (z : Diagonal t s r A) (i j : LinesOf t s r A ⊕ Unit) (x) :
    scale z ((odd t s r A pos).root i j x) = (extend z.val i * extend z.val j) •
      (odd t s r A pos).root i j (scale z x) := by
  refine root_weight _ (z := extend z.val) ?_ i j x
  rintro (k|u)
  · exact z.property.1 k
  · exact one_mul _

end BMSZ.Counting.RealMatrix.Imaginary
