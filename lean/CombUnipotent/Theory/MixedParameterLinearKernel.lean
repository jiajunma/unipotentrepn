import CombUnipotent.Theory.MixedParameterLinearRanks

/-! # A unique flag on the maximal nilpotent orbit -/

noncomputable section
namespace BMSZ.Theory.MixedParameter
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open GoodTower GoodCoinvariant GoodParameter
open scoped Classical ComplexConjugate

namespace Segment
open Module LinearMap
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {T : Module.End ℂ V} {xs ys : DualPart}

theorem kernel_dimension (t : HasColumns T xs) (i : ℕ) :
    finrank ℂ (ker (T^i)) = (xs.take i).sum := by
  have ht := (T^i).finrank_range_add_finrank_ker
  change powerRank T i + _ = _ at ht
  rw [t] at ht
  have he := List.sum_take_add_sum_drop xs i
  rw [t.size] at he
  omega

def kernels (t : HasColumns T xs) : Lowered T xs where
  flag i := ker (T^i)
  mono := by
    intro i j hij x hx
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hij
    change x ∈ ker (T^(i+l))
    rw [add_comm,pow_add,Module.End.mul_eq_comp]
    exact ker_le_ker_comp _ _ hx
  zero := by rw [pow_zero]; exact ker_id
  total := by
    have ht := t xs.length
    rw [powerRank,List.drop_length,List.sum_nil] at ht
    rw [range_eq_bot.mp (Submodule.finrank_eq_zero.mp ht),ker_zero]
  dim := kernel_dimension t
  step := by
    intro i x hx
    rw [pow_succ,Module.End.mul_eq_comp,mem_ker,comp_apply] at hx
    exact hx

theorem Lowered.unique (t : HasColumns T xs) (h : Lowered T xs) : h = kernels t := by
  have e : h.flag = (kernels t).flag := funext fun i ↦
    Submodule.eq_of_le_of_finrank_eq (h.kills i) ((h.dim i).trans (kernel_dimension t i).symm)
  have ext (a b : Lowered T xs) (f : a.flag = b.flag) : a = b := by
    cases a
    cases b
    cases f
    rfl
  exact ext _ _ e

end Segment

end BMSZ.Theory.MixedParameter
