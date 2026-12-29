import CombUnipotent.Analysis.NativeRallisSpectrumIdentify

/-! # Closed range from division of the nonzero compact coefficients -/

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


abbrev Types (Y : Sections R) := {V : Submodule ℂ Y.X // Simple Y V}

def Acts (T : Y.X →L[ℂ] Y.X) (c : Types Y → ℂ) : Prop :=
  ∀ V : Types Y, ∀ v ∈ V.val, T v = c V • v

def Multiplier (c : Types Y → ℂ) : Prop :=
  ∀ x : Y.X, ∃ y : Y.X, ∀ V : Types Y, component S V.prop y = c V • component S V.prop x

variable (ha : CountableTypes Y) (T : Y.X →L[ℂ] Y.X) (ht : Commutes Y T.toLinearMap)

include ha ht

theorem scalars : ∃ c, Acts T c := by
  choose c h using (fun V : Types Y ↦ eigen V.prop ht ha)
  exact ⟨c,h⟩

theorem closed_range (hm : CW.ModuleOf R Y.τ)
    (c : Types Y → ℂ) (hc : Acts T c) (hd : Multiplier S (fun V ↦ (c V)⁻¹)) :
    IsClosed (Set.range T) := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨y,hy⟩ := hd x
  refine ⟨y,sub_eq_zero.mp (detected S hm _ ?_)⟩
  intro V hV
  let W : Types Y := ⟨V,hV⟩
  rw [map_sub,diagonal S hV ha hm T ht (hc W) y,sub_eq_zero]
  change c W • component S W.prop y = component S W.prop x
  by_cases hn : c W = 0
  · have hz : Set.range T ⊆ ((component S W.prop).ker : Set Y.X) := by
      rintro _ ⟨w,rfl⟩
      change component S W.prop (T w) = 0
      rw [diagonal S W.prop ha hm T ht (hc W) w,hn,zero_smul]
    rw [hn,zero_smul]
    exact (show component S W.prop x = 0 from
      closure_minimal hz (component S W.prop).isClosed_ker hx).symm
  rw [hy W,smul_smul,mul_inv_cancel₀ hn,one_smul]
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
