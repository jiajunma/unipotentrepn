import CombUnipotent.Analysis.NativeRallisSpectrumSum

/-! # Differentiating the full series of projected compact functions -/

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
  {V W : Submodule ℂ Y.X}

open Theory.SiegelBarrier (pair definite adjoint)


variable {b : Types Y → ℂ} (ha : Absolute S b)

def expansion (b : Types Y → ℂ) (x : Y.X) := ∑' V, term S b x V

theorem term_derivative {d : ℝ → R.native.K} (hd : Direction d)
    {A : Y.X →L[ℂ] Y.X} (hA : Generates Y d A)
    (x : Y.X) (V : Types Y) (k : R.native.K) (t : ℝ) :
    HasDerivAt (fun s ↦ term S b x V (k*d s)) (term S b (A x) V (k*d t)) t := by
  have h : HasDerivAt (fun s ↦ term S b x V (k*d (t+s))) (term S b (A x) V (k*d t)) 0 := by
    have hh := hA (component S V.prop x)
      ((ContinuousMap.evalCLM ℂ (k*d t)).comp S.compact)
    change HasDerivAt (fun s ↦ S.compact (Y.τ (d s).val (component S V.prop x)) (k*d t))
      (S.compact (A (component S V.prop x)) (k*d t)) 0 at hh
    simp only [SiegelBarrier.shift,differentiate S hA] at hh
    simp only [term,smul_apply,smul_eq_mul,hd.add,← mul_assoc]
    exact hh.const_mul (b V)
  rw [← sub_self t] at h
  simpa only [add_sub_cancel] using h.comp_sub_const t t

include ha

theorem series_apply (x : Y.X) (k : R.native.K) :
    expansion S b x k = ∑' V, term S b x V k :=
  (ContinuousMap.evalCLM ℂ k).map_tsum (ha x).of_norm

theorem series_derivative {d : ℝ → R.native.K} (hd : Direction d)
    {A : Y.X →L[ℂ] Y.X} (hA : Generates Y d A) (x : Y.X) (k : R.native.K) :
    HasDerivAt (fun t ↦ expansion S b x (k*d t)) (expansion S b (A x) k) 0 := by
  have he : Summable (fun V ↦ term S b x V (k*d 0)) :=
    (ha x).of_norm_bounded (fun V ↦ (term S b x V).norm_coe_le_norm _)
  have h := hasDerivAt_tsum (g := fun V t ↦ term S b x V (k*d t))
    (g' := fun V t ↦ term S b (A x) V (k*d t)) (ha (A x))
    (fun V t ↦ term_derivative S hd hA x V k t)
    (fun V t ↦ (term S b (A x) V).norm_coe_le_norm _) he 0
  simpa only [hd.zero,mul_one,series_apply S ha] using h
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
