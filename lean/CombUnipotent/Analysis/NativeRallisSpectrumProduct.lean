import CombUnipotent.Analysis.NativeRallisSpectrumRecurrence

/-! # The product which telescopes the regular adjacent steps -/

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
variable {n : ℕ} {x y : Fin n → ℤ} {i : Fin n}


def offset (x : Fin n → ℤ) (i : Fin n) : ℤ :=
  let m := x i - 2 * (i.val:ℤ) - 1
  if m = 0 then 1 else m

def weight (x : Fin n → ℤ) : ℂ := ∏ i, (offset x i:ℂ)

theorem offset_ne (x : Fin n → ℤ) (i : Fin n) : offset x i ≠ 0 := by
  simp only [offset]
  split <;> simp_all

theorem weight_ne (x : Fin n → ℤ) : weight x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Int.cast_ne_zero.mpr (offset_ne x i)

theorem weight_step (h : Adjacent x y i) (hn : SiegelTube.product i x ≠ 0) :
    ∃ z : ℂ, weight x = stepWeight true x i * z ∧ weight y = stepWeight false x i * z := by
  obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hn
  have ha : (offset x i:ℂ) = stepWeight true x i := by
    simp only [offset,ite_eq_right hl,stepWeight,ite_true,Int.cast_sub,Int.cast_one,
      Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  have hb : (offset y i:ℂ) = stepWeight false x i := by
    have hm : y i - 2 * (i.val:ℤ) - 1 = x i - 2 * (i.val:ℤ) := by rw [h.move]; ring
    simp only [offset,hm,ite_eq_right hr,stepWeight,Bool.false_eq_true,ite_false,Int.cast_sub,
      Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
  let I := Finset.univ.erase i
  refine ⟨∏ j ∈ I, (offset x j:ℂ),?_,?_⟩
  · rw [weight,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),ha]
  rw [weight,← Finset.mul_prod_erase _ _ (Finset.mem_univ i),hb]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    simp only [offset,h.same j (Finset.mem_erase.mp hj).1]

def scale (r : Bool) (x : Fin n → ℤ) := if r then (weight x)⁻¹ else weight x

theorem scale_ne (r : Bool) (x : Fin n → ℤ) : scale r x ≠ 0 := by
  cases r <;> simp [scale,weight_ne]

variable {r : Bool} {l : (Fin n → ℤ) → ℂ} (h : Recurs r l)
include h

theorem constant_step (ha : Adjacent x y i) (hn : SiegelTube.product i x ≠ 0) :
    l x * scale r x = l y * scale r y := by
  obtain ⟨z,hx,hy⟩ := weight_step ha hn
  have e := h ha
  cases r
  · change l x * weight x = l y * weight y
    rw [hx,hy,← mul_assoc,← mul_assoc]
    exact congrArg (· * z) e.symm
  change l x * (weight x)⁻¹ = l y * (weight y)⁻¹
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_eq_div_iff (weight_ne x) (weight_ne y),hx,hy,
    ← mul_assoc,← mul_assoc]
  exact congrArg (· * z) e.symm

theorem constant_link (hl : SiegelTube.Linked x y) :
    l x * scale r x = l y * scale r y := by
  refine (SiegelTube.transfer hl (P := fun t ↦ l x * scale r x = l t * scale r t) ?_).mp rfl
  intro u v hu hv i c he e
  apply e.trans
  rcases he.pair with ⟨hm,hc⟩ | ⟨hm,hc⟩
  · exact constant_step h ⟨hu,hv,hm,he.same⟩ (hc ▸ he.nonzero)
  exact (constant_step h ⟨hv,hu,hm,(SiegelTube.reverse he).same⟩ (hc ▸ he.nonzero)).symm
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
