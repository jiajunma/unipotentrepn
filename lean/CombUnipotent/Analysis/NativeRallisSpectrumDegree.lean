import CombUnipotent.Analysis.NativeRallisSpectrumModes

/-! # Degree and dimension estimates for linear substitutions of skew polynomials -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open Theory Theory.GoodIntegral Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open Symplectic Symplectic.Two RootDensity ActualMargins
open OscillatorChoice.Rallis Family Family.SiegelFactors OpenCell OpenCell.Compact
open StarExact.IntegralTests Topology
open CW.Images SiegelFrobenius
open scoped Classical

attribute [local instance] Two.model_poly QuotientDual.polynormable_quotient
  QuotientDual.first_quotient StarExact.full_smul StarExact.full_t2
  dk_compact dk_count dk_right dk_finite dk_open dk_inv

open Diagonal.Forms SiegelResidual
attribute [local instance] dk_left locally σfinite ClassicalGroup.inv
  NativePlane.locally_small NativePlane.locally_large

open MeasureTheory QuotientDual StarExact BMSZ.Analysis.Positive
open BMSZ.Analysis.SectionTen.Moment.Cycle.Stabilizer.FamilyBounds Bar
open scoped ComplexConjugate

open Theory.SiegelBarrier (Simple Stable)
open Module
namespace ScalarSpectrum
open Fischer Fischer.Skew Fischer.Skew.Compact
open MvPolynomial

variable {ι : Type} [Fintype ι]

theorem motion_degree (A : ι → ι → ℂ) (p : Poly ι) :
    (Motion.apply A p).totalDegree ≤ p.totalDegree := by
  have hc (i) : (Motion.coordinate A i).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    intro j _
    exact (totalDegree_smul_le _ _).trans (totalDegree_X j).le
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [Motion.apply,aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show algebraMap ℂ (Poly ι) = MvPolynomial.C from rfl,totalDegree_C,zero_add,Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hm))
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ (hc i)).trans_eq (mul_one _))

theorem polynomial_rank (ι : Type) [Fintype ι] (N : ℕ) :
    finrank ℂ (restrictDegree ι ℂ N) ≤ (N+1)^Fintype.card ι := by
  let V := restrictDegree ι ℂ N
  let atIndex (f : ι → Fin (N+1)) : ι →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i ↦ (f i).val)
  let L : V →ₗ[ℂ] ((ι → Fin (N+1)) → ℂ) :=
    LinearMap.pi fun f ↦ (lcoeff ℂ (atIndex f)).comp V.subtype
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro p hp
    apply Subtype.ext
    apply MvPolynomial.ext
    intro m
    change p.val.coeff m = 0
    by_contra hn
    have h := (mem_restrictDegree _ _ _).mp p.prop m (mem_support_iff.mpr hn)
    let f (i) : Fin (N+1) := ⟨m i,Nat.lt_succ_of_le (h i)⟩
    have he : atIndex f = m := by ext1 i; simp [atIndex,f]
    have hz : p.val.coeff (atIndex f) = 0 := congrFun hp f
    exact hn (he ▸ hz)
  simpa [V,Fintype.card_fun] using LinearMap.finrank_le_finrank_of_injective hi

variable {n : ℕ}

theorem transform_degree (b : Bool) (p : Tube.Polynomials n) :
    Tube.Picture.transforms b p ≤ restrictDegree _ ℂ p.totalDegree := by
  apply Submodule.span_le.mpr
  rintro _ ⟨M,_,rfl⟩
  exact restrictTotalDegree_le_restrictDegree _ _ _ ((mem_restrictTotalDegree _ _ _).mpr
    (motion_degree _ _))
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
