import CombUnipotent.Analysis.NativeRallisSpectrumDense

/-! # Simultaneous diagonalization on the full smooth scalar induction -/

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


theorem simple_eq (hV : Simple Y V) (hW : Simple Y W) {x : Y.X}
    (hv : x ∈ V) (hw : x ∈ W) (hx : x ≠ 0) : V = W := by
  have ha : SiegelBarrier.Stable Y (V ⊓ W) :=
    fun k y hy ↦ ⟨hV.stable k y hy.1,hW.stable k y hy.2⟩
  have hn := (V ⊓ W).ne_bot_iff.mpr ⟨x,⟨hv,hw⟩,hx⟩
  exact le_antisymm ((hV.simple _ inf_le_left ha hn).trans inf_le_right)
    ((hW.simple _ inf_le_right ha hn).trans inf_le_left)

def component (hV : Simple Y V) : Y.X →L[ℂ] Y.X :=
  let := hV.finite
  project S V

variable (hV : Simple Y V)

theorem component_id {x : Y.X} (hx : x ∈ V) : component S hV x = x :=
  let := hV.finite
  project_id S hx

theorem component_mem (x : Y.X) : component S hV x ∈ V :=
  let := hV.finite
  project_mem S x

theorem component_commutes : Commutes Y (component S hV).toLinearMap :=
  let := hV.finite
  project_commutes S hV.stable

theorem component_zero (ha : CountableTypes Y) (hW : Simple Y W)
    (hne : V ≠ W) {x : Y.X} (hx : x ∈ W) : component S hV x = 0 := by
  by_contra h
  exact hne (simple_eq hV hW (component_mem S hV x)
    (preserves hW (component_commutes S hV) ha x hx) h)

theorem diagonal (ha : CountableTypes Y) (hm : CW.ModuleOf R Y.τ)
    (T : Y.X →L[ℂ] Y.X) (h : Commutes Y T.toLinearMap)
    {z : ℂ} (hz : ∀ v ∈ V, T v = z • v) (x : Y.X) :
    component S hV (T x) = z • component S hV x := by
  let L := (component S hV).comp T - z • component S hV
  have he (y : Y.X) : y ∈ L.ker ↔ component S hV (T y) = z • component S hV y :=
    sub_eq_zero
  apply (he x).mp
  refine total S hm L.ker L.isClosed_ker (fun W hW y hy ↦ (he _).mpr ?_) x
  by_cases hw : V = W
  · subst W
    rw [hz _ hy,map_smul]
  have hty : T y ∈ W := preserves hW h ha y hy
  rw [component_zero S hV ha hW hw hty,
    component_zero S hV ha hW hw hy,smul_zero]

theorem detected (hm : CW.ModuleOf R Y.τ) (x : Y.X)
    (h : ∀ V, ∀ hV : Simple Y V, component S hV x = 0) : x = 0 := by
  apply definite S
  apply total S hm (testAt S x).ker (testAt S x).isClosed_ker _ x
  intro W hW w hw
  have := hW.finite
  change pair S x w = 0
  have he : project S W x = 0 := h W hW
  rw [pair_symm,← project_pair S x w hw,he,map_zero,map_zero]
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
