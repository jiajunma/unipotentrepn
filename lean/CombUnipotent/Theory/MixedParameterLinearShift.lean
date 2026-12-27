import CombUnipotent.Theory.MixedParameterLinearKernel

/-! # Adding one column at the head of a Jordan diagram -/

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
variable {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

def shift (j : V →ₗ[ℂ] U) (T : Module.End ℂ V) : Module.End ℂ (U × V) :=
  (j.prod T).comp (LinearMap.snd _ _ _)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] in
theorem shift_pow (j : V →ₗ[ℂ] U) (T : Module.End ℂ V) (i : ℕ) :
    shift j T ^ (i+1) = (j.prod T) ∘ₗ (T^i) ∘ₗ (LinearMap.snd _ _ _) := by
  induction i with
  | zero => ext x <;> simp [shift]
  | succ i ih =>
    rw [pow_succ',ih]
    ext x <;> simp [shift,pow_succ']

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] in
theorem shift_rank (j : V →ₗ[ℂ] U) (hj : Function.Injective (j.prod T)) (i : ℕ) :
    powerRank (shift j T) (i+1) = powerRank T i := by
  rw [powerRank,shift_pow,range_comp,
    range_comp_of_range_eq_top _ (range_eq_top.mpr snd_surjective)]
  exact (Submodule.equivMapOfInjective _ hj _).finrank_eq.symm

theorem shift_columns (j : V →ₗ[ℂ] U) (hj : Function.Injective (j.prod T))
    (t : HasColumns T xs) : HasColumns (shift j T) (finrank ℂ U :: xs) := by
  rintro (_|i)
  · rw [Orbit.rank_zero,finrank_prod,List.drop_zero,List.sum_cons,t.size]
  · exact (shift_rank j hj i).trans (t i)

end Segment

end BMSZ.Theory.MixedParameter
