import CombUnipotent.Cartans.RealMatrixInvariants
import CombUnipotent.Cartans.RealMatrixSeparation

/-! # Intrinsic line counts for split, compact and complex Cartan coordinates -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Change
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum Lines RealTorus FormData

variable {t s r : ℕ} {A : Type}

def split : Axes t s r A → Bool
  | inr (inr _) => true
  | _ => false

theorem real_fixed (i : LinesOf t s r A) :
    (paired t s r A).real i = i ↔ split i.1 = true := by
  change bar _ _ _ _ _ = _ ↔ _
  rcases i with ⟨⟨u,_|_⟩|((u|v)|a),b⟩ <;> cases b <;>
    norm_num [split,bar,onLines_apply,realAction,compact,complexPair]

variable (t s r : ℕ) (A : Type)

def torus : Set (LinesOf t s r A → ℂ) := {z | Torus z}
def augmented : Set (LinesOf t s r A ⊕ Unit → ℂ) :=
  {u | ∃ z, Torus z ∧ u = extend z}

variable [DecidableEq A]

theorem separate : separates (torus t s r A) :=
  fun i _ h ↦ ⟨probe i,probe_torus i,probe_separates h⟩

theorem separate_odd : separates (augmented t s r A) := by
  rintro (i|i) (j|j) h
  · exact ⟨extend (probe i),⟨probe i,probe_torus i,rfl⟩,probe_separates (by simpa using h)⟩
  · exact ⟨extend (probe i),⟨probe i,probe_torus i,rfl⟩,separates_one i⟩
  · exact ⟨extend (probe j),⟨probe j,probe_torus j,rfl⟩,(separates_one j).symm⟩
  · exact (h rfl).elim

variable [Fintype A]

theorem split_count : count (paired t s r A).real = 2 * Fintype.card A := by
  rw [count,Fintype.sum_prod_type]
  simp [real_fixed,split,Fintype.sum_sum_type,mul_comm]

theorem compact_count : count (paired t s r A).grade = 2 * (s + r) := by
  rw [count,Fintype.sum_prod_type]
  simp [paired_fixed,compactAxis,Fintype.sum_sum_type,mul_comm]

attribute [local instance] oddDecidable

private theorem add_one {I : Type} [Fintype I] [DecidableEq I]
    (p : Perm I) : count (sumCongr p (Equiv.refl Unit)) = count p + 1 := by
  rw [count,Fintype.sum_sum_type]
  simp [count]

theorem split_count_odd (pos : Bool) :
    count (odd t s r A pos).real = 2 * Fintype.card A + 1 := by
  rw [← split_count t s r A]
  exact add_one _

theorem compact_count_odd (pos : Bool) :
    count (odd t s r A pos).grade = 2 * (s + r) + 1 := by
  have he : (odd t s r A pos).grade = sumCongr (paired t s r A).grade (Equiv.refl Unit) := by
    apply Equiv.ext
    rintro (i|i) <;> rfl
  rw [he,add_one,compact_count]

omit [DecidableEq A] in
theorem odd_card : Fintype.card (LinesOf t s r A ⊕ Unit) =
    4*t + 2*Fintype.card A + 2*(s+r) + 1 := by
  rw [Fintype.card_sum,paired_card,Fintype.card_unit]
  omega

end BMSZ.Counting.RealMatrix.Change
