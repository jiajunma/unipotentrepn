import CombUnipotent.Theory.MixedParameterLinearWeights

/-! # The orbit bound from a lowered complex flag -/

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

/-- A complex flag of the prescribed block sizes, with zero induced
endomorphism on each successive quotient. -/
structure Lowered (T : Module.End ℂ V) (xs : DualPart) where
  flag : ℕ → Submodule ℂ V
  mono : Monotone flag
  zero : flag 0 = ⊥
  total : flag xs.length = ⊤
  dim : ∀ i, finrank ℂ (flag i) = (xs.take i).sum
  step : ∀ i x, x ∈ flag (i+1) → T x ∈ flag i

namespace Lowered
variable (h : Lowered T xs)

omit [FiniteDimensional ℂ V] in
include h in
theorem size : xs.sum = finrank ℂ V := by
  have h' := h.dim xs.length
  rw [h.total,finrank_top,List.take_length] at h'
  exact h'.symm

omit [FiniteDimensional ℂ V] in
theorem kills (i : ℕ) : h.flag i ≤ ker (T^i) := by
  induction i with
  | zero => rw [h.zero]; exact bot_le
  | succ i ih =>
    intro x hx
    rw [pow_succ,Module.End.mul_eq_comp,mem_ker,comp_apply]
    exact ih (h.step i x hx)

include h in
theorem rank (i : ℕ) : powerRank T i ≤ (xs.drop i).sum := by
  have hf := Submodule.finrank_mono (h.kills i)
  rw [h.dim] at hf
  have ht := (T^i).finrank_range_add_finrank_ker
  have he := List.sum_take_add_sum_drop xs i
  rw [h.size] at he
  unfold powerRank
  omega

omit [FiniteDimensional ℂ V] in
include h in
theorem nilpotent : T ^ xs.length = 0 := by
  apply ker_eq_top.mp
  exact top_unique (h.total ▸ h.kills xs.length)

include h in
theorem dominance (t : HasColumns T ys) : Dominates xs ys :=
  (dominates_iff_ranks (h.size.trans t.size.symm)).mpr (fun i ↦ (t i) ▸ h.rank i)

end Lowered
end Segment

end BMSZ.Theory.MixedParameter
