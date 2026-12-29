import CombUnipotent.Annihilator.SimpleSigns
import CombUnipotent.Annihilator.AbsoluteNumerator

/-! # Partitions with the simple root removed -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Flag.Roots
open Module Wall
open scoped Classical

variable {D : LieData} {B : Flag D} (R : B.Roots)

def offSimple (a : R.simples) (b : R.positive) : R.positive :=
  if h : b = a.val then a.val else ⟨_,R.simple_preserves a b h⟩

theorem off_self (a : R.simples) : R.offSimple a a.val = a.val := by
  simp [offSimple]

theorem off_value (a : R.simples) (b : R.positive) (h : b ≠ a.val) :
    (R.offSimple a b).val = R.reflect a.val b.val := by
  rw [offSimple,dite_eq_right h]

theorem off_involutive (a : R.simples) : Function.Involutive (R.offSimple a) := by
  intro b
  by_cases h : b = a.val
  · rw [h,R.off_self,R.off_self]
  have he : R.offSimple a b ≠ a.val := by
    intro e
    have hu : R.reflect a.val b.val = a.val.val :=
      (R.off_value a b h).symm.trans (congrArg Subtype.val e)
    have hn : b.val = -a.val.val := by
      rw [← R.reflect_self a.val,← hu]
      exact ((R.reflect a.val).symm_apply_apply b.val).symm
    obtain ⟨H,hH⟩ := R.positive_cartan
    have hp := hH b
    rw [hn,LinearMap.neg_apply,Complex.neg_re] at hp
    linarith [hH a.val]
  apply Subtype.ext
  rw [R.off_value a _ he,R.off_value a b h]
  exact (R.reflect a.val).symm_apply_apply _

theorem total_off (a : R.simples) (m : R.Exponents) (h : m a.val = 0) :
    R.total (m ∘ R.offSimple a) = R.reflect a.val (R.total m) := by
  let e : Equiv.Perm R.positive := (R.off_involutive a).toPerm
  rw [total,total,map_sum]
  apply Fintype.sum_equiv e
  intro b
  change m (R.offSimple a b) • b.val =
    R.reflect a.val (m (R.offSimple a b) • (R.offSimple a b).val)
  by_cases hb : b = a.val
  · rw [hb,R.off_self,h,zero_smul,map_zero]
  rw [map_nsmul,R.off_value a b hb]
  exact congrArg (fun x : B.Weight ↦ m (R.offSimple a b) • x)
    ((R.reflect a.val).symm_apply_apply b.val).symm

def flipPartition (a : R.simples) {γ : B.Weight} (m : R.Partitions [a.val] γ) :
    R.Partitions [a.val] (R.reflect a.val γ) :=
  ⟨m.val ∘ R.offSimple a,
    by rw [R.total_off a _ (m.prop.2 _ List.mem_cons_self),m.prop.1],
    by
      intro b hb
      rw [List.mem_singleton] at hb
      rw [Function.comp_apply,hb,R.off_self]
      exact m.prop.2 _ List.mem_cons_self⟩

theorem reflect_partition (a : R.simples) (γ : B.Weight) :
    Nat.card (R.Partitions [a.val] γ) =
      Nat.card (R.Partitions [a.val] (R.reflect a.val γ)) := by
  let e : R.Partitions [a.val] γ ≃ R.Partitions [a.val] (R.reflect a.val γ) :=
    { toFun := R.flipPartition a
      invFun := fun m ↦ ⟨m.val ∘ R.offSimple a,
        by
          rw [R.total_off a _ (m.prop.2 _ List.mem_cons_self),m.prop.1]
          exact (R.reflect a.val).symm_apply_apply _,
        (R.flipPartition a m).prop.2⟩
      left_inv := fun m ↦ Subtype.ext (funext fun b ↦ congrArg m.val (R.off_involutive a b))
      right_inv := fun m ↦ Subtype.ext (funext fun b ↦ congrArg m.val (R.off_involutive a b)) }
  exact Nat.card_congr e

theorem reflect_difference (a : R.simples) (ν μ : B.Weight) :
    R.difference [a.val] (R.partitionFunction (R.reflect a.val ν)) (R.reflect a.val μ) =
      R.difference [a.val] (R.partitionFunction ν) μ := by
  rw [R.cancellation R.positive_cartan _ _ (by simp),R.cancellation R.positive_cartan _ _ (by simp),
    ← map_sub,← R.reflect_partition]

end BMSZ.Counting.Continuation.AV.Flag.Roots
