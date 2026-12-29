import CombUnipotent.Analysis.NativeRallisSpectrumStep

/-! # The Fischer coefficient in either orientation including singular edges -/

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
variable {R : ClassicalGroup} {Y : Sections R}

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {j : Cases s xs} {u : F.Coordinates j}
  {ψ : u.frame.native.large →* ℂ} (S : ScalarSection u ψ Y)
  {Z : Sections R} (B : ScalarSection u (reciprocal ψ) Z)
  {n : ℕ} (D : Tube.Picture S n)

open Fischer Fischer.Skew Fischer.Skew.Compact Fischer.Skew.Compact.Casimir
open Fischer.Motion Fischer.Variation
open Complex (I)


variable {x y : Fin n → ℤ} {i : Fin n} {p v : Tube.Polynomials n} {a : ℤ}

def stepWeight (r : Bool) (x : Fin n → ℤ) (i : Fin n) : ℂ :=
  if r then (x i:ℂ) - 2 * i.val - 1 else (x i:ℂ) - 2 * i.val

theorem step_skew (a : ℤ) (i : Fin n) (hp : Alternating p) (r : Bool) :
    step r a i p ∈ skewSpace n := by
  have h := Casimir.skew a i hp
  rw [Casimir.formula a i hp] at h
  have hd := (Submodule.smul_mem_iff _ (by norm_num : (4:ℂ) ≠ 0)).mp h
  cases r
  · exact hd
  exact (skewSpace n).sub_mem hd (skew_mul (Skew.Compact.at_entry _ _) hp)

theorem sub_coefficient (w u v : Tube.Polynomials n) :
    Fischer.pairing w (u - v) = Fischer.pairing w u - Fischer.pairing w v := by
  rw [eq_sub_iff_add_eq,← Fischer.add_right,sub_add_cancel]

theorem step_coefficient (h : Adjacent x y i) (hp : Skew.Compact.Model p (liftWeight x a))
    (hv : Skew.Compact.Model v (liftWeight y a)) (r : Bool) :
    Fischer.pairing v (step r a i p) = stepWeight r x i * Fischer.pairing v (edge i * p) := by
  have he := Casimir.coefficient h hp hv
  rw [Casimir.formula a i hp.skew,Fischer.smul_right,map_ofNat,mul_assoc] at he
  have h' := mul_left_cancel₀ (by norm_num : (4:ℂ) ≠ 0) he
  cases r
  · exact h'
  change Fischer.pairing v (Casimir.direction a i p - edge i * p) = (_ - 1) * _
  rw [sub_coefficient,h',sub_one_mul]

theorem edge_detect (h : Adjacent x y i) (hp : Skew.Compact.Model p (liftWeight x a))
    (hv : Skew.Compact.Model v (liftWeight y a))
    (hn : 0 < (Fischer.pairing (MvPolynomial.pderiv (Skew.diagonal i) v) p).re)
    (W : Submodule ℂ (Tube.Polynomials n)) (hw : Proj.Stable W) (he : v ∉ W)
    (r : Bool) (b c : ℂ) (hu : b • step r a i p - c • step (!r) a i p ∈ W) :
    b * stepWeight r x i = c * stepWeight (!r) x i := by
  have hf : Fischer.pairing v (edge i * p) ≠ 0 := by
    rw [edge,skew_coefficient hv.skew]
    refine mul_ne_zero two_ne_zero ?_
    intro hz
    change Fischer.pairing (MvPolynomial.pderiv (Skew.diagonal i) v) p = 0 at hz
    rw [hz,Complex.zero_re] at hn
    exact lt_irrefl _ hn
  have hs := (skewSpace n).sub_mem ((skewSpace n).smul_mem b (step_skew a i hp.skew r))
    ((skewSpace n).smul_mem c (step_skew a i hp.skew (!r)))
  by_contra hne
  apply he
  refine detect' hw hv hu hs ?_
  rw [sub_coefficient,Fischer.smul_right,Fischer.smul_right,step_coefficient h hp hv,
    step_coefficient h hp hv,← mul_assoc,← mul_assoc,← sub_mul]
  refine mul_ne_zero (sub_ne_zero.mpr fun e ↦ hne ?_) hf
  apply (starRingEnd ℂ).injective
  cases r <;> simpa [stepWeight,map_ofNat] using e
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
