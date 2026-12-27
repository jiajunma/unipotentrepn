import CombUnipotent.Analysis.IntegralFockCoinvariant
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! # Quadratic Weyl operators in normal order -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.Fock
open MvPolynomial
open scoped Classical

/-- Normal ordering places the scalar correction together with the first-order
and second-order differential terms. The quadratic creation polynomial is separate. -/
structure Tail (ι : Type*) where
  scalar : ℂ
  mixed : ι → ι → ℂ
  annihilation : ι → ι → ℂ

namespace Tail
variable {ι : Type*} [Fintype ι] (R : Tail ι)

def apply (p : Pol ι) : Pol ι :=
  R.scalar • p + ∑ i, ∑ j,
    (R.mixed i j • (X i * pderiv j p) + R.annihilation i j • pderiv i (pderiv j p))

def op (f : Pol ι) : Module.End ℂ (Pol ι) :=
  LinearMap.mul ℂ _ f + (R.scalar • LinearMap.id + ∑ i, ∑ j,
    (R.mixed i j • ((LinearMap.mul ℂ _ (X i)).comp (pderiv j).toLinearMap) +
      R.annihilation i j • ((pderiv i).toLinearMap.comp (pderiv j).toLinearMap)))

omit [Fintype ι] in
theorem mixed_degree (i j : ι) {d : ℕ} {p : Pol ι} (hp : IsHomogeneous p d) :
    totalDegree (X i * pderiv j p) ≤ d := by
  cases d with
  | zero =>
    have h := homogeneousComponent_of_mem (m := 0)
      ((mem_homogeneousSubmodule _ _).mpr hp)
    rw [homogeneousComponent_zero,ite_eq_left rfl] at h
    rw [← h,pderiv_C,mul_zero,totalDegree_zero]
  | succ d =>
    have h := degree_le ((isHomogeneous_X ℂ i).mul (hp.pderiv (i := j)))
    exact h.trans (by omega)

theorem degree (d : ℕ) (p : Slot ι d) : totalDegree (R.apply p.val) ≤ d := by
  let S := restrictTotalDegree ι ℂ d
  have hp := (mem_homogeneousSubmodule _ _).mp p.property
  apply (mem_restrictTotalDegree _ _ _).mp
  refine S.add_mem (S.smul_mem _ ((mem_restrictTotalDegree _ _ _).mpr (slot_degree p)))
    (S.sum_mem fun i _ ↦ S.sum_mem fun j _ ↦ S.add_mem (S.smul_mem _
      ((mem_restrictTotalDegree _ _ _).mpr (mixed_degree i j hp))) (S.smul_mem _
      ((mem_restrictTotalDegree _ _ _).mpr ?_)))
  exact (degree_le (hp.pderiv.pderiv (i := i))).trans (by omega)

theorem op_apply (f p : Pol ι) : R.op f p = f*p + R.apply p := by
  simp [op,apply,LinearMap.sum_apply]

end Tail
end BMSZ.Analysis.SectionTen.Moment.Fock
