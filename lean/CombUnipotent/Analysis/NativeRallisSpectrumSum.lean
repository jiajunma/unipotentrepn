import CombUnipotent.Analysis.NativeRallisSpectrumLattice

/-! # Absolute uniform convergence of compact multipliers of bounded order -/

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

def term (b : Types Y → ℂ) (x : Y.X) (V : Types Y) : C(R.native.K,ℂ) :=
  b V • S.compact (component S V.prop x)

def Absolute (b : Types Y → ℂ) : Prop :=
  ∀ x : Y.X, Summable (fun V ↦ ‖term S b x V‖)

include C in
theorem representatives :
    ∃ a : Types Y → (Fin n → ℤ), Function.Injective a ∧
      ∀ V, Antitone (a V) ∧ C.label (a V) = V.val := by
  choose a h using fun V : Types Y ↦ C.classify V.val V.prop
  refine ⟨a,fun V W e ↦ Subtype.ext ?_,h⟩
  rw [← (h V).2,e,(h W).2]

theorem absolute (hr : Rapid S D C) (b : Types Y → ℂ)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ w (hw : Antitone w),
      ‖b ⟨C.label w,C.simple w hw⟩‖ ≤ M * (1+‖w‖)^n) : Absolute S b := by
  obtain ⟨a,hi,ha⟩ := representatives S D C
  obtain ⟨M,hM,hb⟩ := hb
  intro x
  obtain ⟨B,hB,ht⟩ := hr x (n+2*n)
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    _ (((lattice_sum n).comp_injective hi).mul_left (M*B))
  intro V
  obtain ⟨hw,he⟩ := ha V
  let w := a V
  have hv : V = ⟨C.label w,C.simple w hw⟩ := Subtype.ext he.symm
  let u := ‖S.compact (component S (C.simple w hw) x)‖
  have hu : 0 ≤ u := norm_nonneg _
  change ‖term S b x V‖ ≤ M*B*majorant w
  conv_lhs => rw [hv,term,norm_smul]
  change ‖b ⟨C.label w,C.simple w hw⟩‖ * u ≤ M*B*majorant w
  refine (mul_le_mul_of_nonneg_right (hb w hw) hu).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lattice_bound w) (mul_nonneg hM hB))
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = M * ((1+‖w‖)^(n+2*n) * u) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ht _ hw) hM
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
