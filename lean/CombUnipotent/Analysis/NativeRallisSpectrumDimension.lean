import CombUnipotent.Analysis.NativeRallisSpectrumHighest

/-! # Polynomial growth of the dimensions of the compact summands -/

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


open Complex (I)
variable {n : ℕ} (D : Tube.Picture S n) (C : D.Types)

open Fischer Fischer.Skew Fischer.Skew.Compact
open MvPolynomial

theorem generated_type (hV : Simple Y V) {x : Y.X} (hx : x ∈ V) (hn : x ≠ 0) :
    V ≤ Tube.generated Y x :=
  hV.simple _ (Tube.generated_le hV.stable hx) (Tube.stable_generated x)
    ((Tube.generated Y x).ne_bot_iff.mpr ⟨x,Tube.contains x,hn⟩)

theorem dimension (hd : D.ViaCongruence) (x : Fin n → ℤ) (hx : Antitone x) :
    (finrank ℂ (C.label x):ℝ) ≤ ((slots n:ℝ) * 2*n + 1) ^ slots n * (1+‖x‖) ^ slots n := by
  obtain ⟨a,p,hp,hb⟩ := controlled hx
  have hv : D.embed false a p ∈ C.label x ∧ D.embed false a p ≠ 0 :=
    C.vector false x hx a p hp
  let U := restrictDegree (Slot (Fin n)) ℂ p.totalDegree
  have h : C.label x ≤ U.map (D.embed false a) :=
    (generated_type (C.simple x hx) hv.1 hv.2).trans
      ((D.generated_map hd false a p).trans (Submodule.map_mono (transform_degree false p)))
  have hi : finrank ℂ (C.label x) ≤ (p.totalDegree+1)^slots n :=
    (Submodule.finrank_mono h).trans ((Submodule.finrank_map_le _ _).trans
      (polynomial_rank _ _))
  rw [← mul_pow]
  exact le_trans (by exact_mod_cast hi) (pow_le_pow_left₀ (by positivity) hb (slots n))

def Rapid : Prop :=
  ∀ x : Y.X, ∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ w (hw : Antitone w),
    (1+‖w‖)^m * ‖S.compact (component S (C.simple w hw) x)‖ ≤ B

theorem rapid (hm : CW.ModuleOf R Y.τ) (hn : 0 < n) (h : Modes S D C)
    (hd : D.ViaCongruence) : Rapid S D C := by
  intro x m
  obtain ⟨B,hB,h'⟩ := weighted S D C hm hn h x (m+slots n)
  refine ⟨B * ((slots n:ℝ) * 2*n + 1) ^ slots n,by positivity,fun w hw ↦ ?_⟩
  have ht := (h' w hw).trans (mul_le_mul_of_nonneg_left (dimension S D C hd w hw) hB)
  rw [pow_add,mul_right_comm,← mul_assoc B] at ht
  exact le_of_mul_le_mul_right ht (by positivity)
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
