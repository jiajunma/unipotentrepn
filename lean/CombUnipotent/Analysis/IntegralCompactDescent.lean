import CombUnipotent.Analysis.IntegralCompactLinear
import CombUnipotent.Analysis.IntegralCycleConstruct

/-! # A bounded cyclic orbit cannot carry a nontrivial unipotent translation -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.Moment.PolynomialImage
open Module
open scoped Classical

open MeasureTheory MvPolynomial QuotientDual
open scoped ComplexConjugate

variable {E T : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup T] [Module ℂ T]

variable {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace E] [SeparatingDual ℂ E]
  (D : K →* Module.End ℂ E)
  (hc : ∀ x, Continuous fun k ↦ D k x)
include hc in
theorem fixed_difference {k : K} {x : E} (h : D k (D k x - x) = D k x - x) :
    D k x = x := by
  let y := D k x - x
  have he (n : ℕ) : D (k^n) x = x + n • y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',map_mul,mul_apply_eq_comp,ih,map_add,map_nsmul,
        show D k y = y from h,add_comm x,add_nsmul,one_smul]
      unfold y
      abel
  apply sub_eq_zero.mp
  change y = 0
  by_contra hy
  obtain ⟨L,hL⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hy
  have ha : Continuous (fun a ↦ ‖L (D a x) - L x‖) :=
    ((L.continuous.comp (hc x)).sub continuous_const).norm
  obtain ⟨b,hb⟩ := (isCompact_range ha).bddAbove
  obtain ⟨n,hn⟩ := exists_nat_gt (b / ‖L y‖)
  have hn' := (div_lt_iff₀ (norm_pos_iff.mpr hL)).mp hn
  have hh : ‖L (D (k^n) x) - L x‖ ≤ b := hb (Set.mem_range_self (k^n))
  rw [he,map_add,add_sub_cancel_left,map_nsmul,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hh
  exact (not_le.mpr hn') hh

end BMSZ.Analysis.SectionTen.Moment.PolynomialImage
