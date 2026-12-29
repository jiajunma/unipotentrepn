import CombUnipotent.Annihilator.Partitions

/-! # The Verma denominator as a finite difference operator -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV
open Module Wall
open scoped Classical Pointwise

variable {D : LieData} {B : Flag D}


namespace Flag.Roots
variable (R : B.Roots)


/-- The coefficient at μ after multiplication by the exponential of −α. -/
def shiftBy (a : R.positive) : Module.End ℂ (B.Weight → ℂ) where
  toFun f μ := f (μ+a.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The factors indexed by the list are applied from right to left. -/
def difference : List R.positive → Module.End ℂ (B.Weight → ℂ)
  | [] => LinearMap.id
  | a::l => (LinearMap.id - R.shiftBy a).comp (difference l)

def denominator : Module.End ℂ (B.Weight → ℂ) :=
  R.difference (Finset.univ : Finset R.positive).toList

def partitionFunction (ν : B.Weight) : B.Weight → ℂ :=
  fun μ ↦ Nat.card (R.Partitions [] (ν-μ))

theorem difference_step (a : R.positive) (l : List R.positive)
    (f : B.Weight → ℂ) (μ : B.Weight) :
    R.difference (a::l) f μ = R.difference l f μ - R.difference l f (μ+a.val) := rfl

theorem cancellation (d : R.PositiveDirection) (ν : B.Weight)
    (l : List R.positive) (hl : l.Nodup) (μ : B.Weight) :
    R.difference l (R.partitionFunction ν) μ = Nat.card (R.Partitions l (ν-μ)) := by
  induction l generalizing μ with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨he,hn⟩ := List.nodup_cons.mp hl
    rw [R.difference_step,ih hn μ,ih hn (μ+a.val),← sub_sub,R.partition_step d he (ν-μ),
      Nat.cast_add,add_sub_cancel_right]

theorem last_partition (ν μ : B.Weight) :
    Nat.card (R.Partitions (Finset.univ : Finset R.positive).toList (ν-μ)) =
      if μ = ν then 1 else 0 := by
  let S := R.Partitions (Finset.univ : Finset R.positive).toList (ν-μ)
  have hz (m : S) : m.val = 0 := funext fun a ↦ m.prop.2 a (by simp)
  split
  · rename_i he
    exact Nat.card_eq_one_iff_exists.mpr
      ⟨⟨0,by rw [he,R.total_zero,sub_self],fun _ _ ↦ rfl⟩,fun m ↦ Subtype.ext (hz m)⟩
  · rename_i he
    have : IsEmpty S := ⟨fun m ↦ he (sub_eq_zero.mp
      (m.prop.1.symm.trans (by rw [hz m,R.total_zero]))).symm⟩
    exact Nat.card_of_isEmpty (α := S)

theorem denominator_partition (d : R.PositiveDirection) (ν μ : B.Weight) :
    R.denominator (R.partitionFunction ν) μ = if μ = ν then 1 else 0 := by
  rw [denominator,R.cancellation d ν _ (Finset.nodup_toList Finset.univ),R.last_partition]
  split <;> simp
end Flag.Roots
end BMSZ.Counting.Continuation.AV
