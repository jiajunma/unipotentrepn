import CombUnipotent.Analysis.NativeRallisSpectrumReconstruct

/-! # Reading every prescribed coefficient after reconstruction -/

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


def against (w : Y.X) : C(R.native.K,ℂ) →L[ℂ] ℂ :=
  let t := scalar_pair (ScalarAdjoint.barMap S.compact) (ContinuousLinearMap.id ℂ C(R.native.K,ℂ))
  ⟨t.form R.dk (toBar w),by
    have h := (t.continuous_form R.dk).comp
      ((continuous_const (y := toBar w)).prodMk (continuous_id (X := C(R.native.K,ℂ))))
    exact h⟩

theorem against_apply (w x : Y.X) : against S w (S.compact x) = pair S w x := rfl

variable (h : CountableTypes Y) {b : Types Y → ℂ} (ha : Absolute S b)

include h ha in
theorem realization (hc : Continuous ψ) : Multiplier S b := by
  intro x
  obtain ⟨y,hy⟩ := reconstruct S ha hc x
  refine ⟨y,fun V ↦ ?_⟩
  have := V.prop.finite
  refine project_unique S y _ (V.val.smul_mem _ (component_mem S V.prop x)) ?_
  intro w hw
  rw [← against_apply S w y,hy,expansion,(against S w).map_tsum (ha x).of_norm,
    tsum_eq_single V]
  · rw [term,map_smul,map_smul,against_apply]
  intro W hwv
  have hne : V.val ≠ W.val := fun he ↦ hwv (Subtype.ext he.symm)
  have he := component_zero S V.prop h W.prop hne (component_mem S W.prop x)
  rw [term,map_smul,against_apply,← project_pair S _ w hw]
  change b W • pair S w (component S V.prop _) = 0
  rw [he,map_zero,smul_zero]

theorem synthesis (hc : Continuous ψ) (hm : CW.ModuleOf R Y.τ)
    {n : ℕ} (hn : 0 < n) (D : Tube.Picture S n) (C : D.Types)
    (hv : D.ViaCongruence) (hD : Modes S D C) :
    Synthesis S D C := fun b hb ↦
  realization S (countable S C) (absolute S D C (rapid S D C hm hn hD hv) b hb) hc
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
