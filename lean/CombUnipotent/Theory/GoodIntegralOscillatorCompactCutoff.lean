import CombUnipotent.Theory.GoodIntegralOscillatorSkewPrincipal
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Linear vector fields preserve finite degree cutoffs -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open MvPolynomial
open scoped Classical ComplexConjugate
namespace OscillatorChoice.Rallis.Fischer
variable {ι : Type} [Fintype ι]
open Module
namespace Proj
variable {S : Submodule ℂ (Poly ι)} {p q : Poly ι}

omit [Fintype ι] in
theorem preserve_degree (i j : ι) (p : Poly ι) :
    (pderiv i p * X j).totalDegree ≤ p.totalDegree := by
  rw [totalDegree]
  apply Finset.sup_le
  intro d hd
  have he := mem_support_iff.mp hd
  have hj : d j ≠ 0 := by
    by_contra h
    apply he
    simp [coeff_mul_X',h,Finsupp.mem_support_iff]
  obtain ⟨m,rfl⟩ := Skew.cut hj
  rw [coeff_mul_X,Skew.detected] at he
  have ht := le_totalDegree (mem_support_iff.mpr he)
  simp only [Finsupp.sum_add_index' (h := fun (_ : ι) (n : ℕ) ↦ n) (fun _ ↦ rfl)
      (fun _ _ _ ↦ rfl),
    Finsupp.sum_single_index (h := fun (_ : ι) (n : ℕ) ↦ n) (by rfl)] at ht ⊢
  exact ht

theorem cutoff (A : ι → ι → ℂ) {k : ℕ} (hp : p ∈ restrictTotalDegree ι ℂ k) :
    field A p ∈ restrictTotalDegree ι ℂ k := by
  let S := restrictTotalDegree ι ℂ k
  refine S.sum_mem (fun i _ ↦ S.sum_mem (fun j _ ↦ S.smul_mem _ ?_))
  exact (mem_restrictTotalDegree _ _ _).mpr
    ((preserve_degree _ _ _).trans ((mem_restrictTotalDegree _ _ _).mp hp))

end Proj
end OscillatorChoice.Rallis.Fischer

end BMSZ.Theory.GoodIntegral
