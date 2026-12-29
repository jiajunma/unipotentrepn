import CombUnipotent.Theory.GoodIntegralJetSections
import CombUnipotent.Analysis.NativeRallisSpectrumStrict

/-! # Invariant differentiation of the Haar form and compact projections -/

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


def Generates (Y : Sections R) (d : ℝ → R.native.K) (A : Y.X →L[ℂ] Y.X) : Prop :=
  ∀ x (L : Y.X →L[ℂ] ℂ), HasDerivAt (fun t ↦ L (Y.τ (d t).val x)) (L (A x)) 0

variable {d : ℝ → R.native.K} {D : Y.X →L[ℂ] Y.X}

include S in
theorem generator (hc : Continuous ψ) (hd : Direction d) :
    ∃ A, Generates Y d A := by
  obtain ⟨m⟩ := Directional.native_multiplication u
  have ht : Direction (fun t ↦ (d t).val) :=
    ⟨continuous_subtypeVal.comp hd.cont,by rw [hd.zero]; rfl,
      fun a b ↦ by rw [hd.add]; rfl⟩
  obtain ⟨A,_,ha⟩ := Directional.infinitesimal_operator
    (Directional.induced_first S m hc) _ ht
  exact ⟨A,ha⟩

theorem differentiate (hD : Generates Y d D) (hV : Simple Y V) (x : Y.X) :
    D (component S hV x) = component S hV (D x) := by
  apply S.inj
  ext1 a
  let L := (ContinuousMap.evalCLM ℂ a).comp S.compact
  change L (D (component S hV x)) = L (component S hV (D x))
  have h (t) : component S hV (Y.τ (d t).val x) = Y.τ (d t).val (component S hV x) :=
    component_commutes S hV _ _
  have ha : HasDerivAt (fun t ↦ L (component S hV (Y.τ (d t).val x)))
      (L (component S hV (D x))) 0 := hD x (L.comp (component S hV))
  simp_rw [h] at ha
  exact (hD _ L).unique ha

theorem integration_by_parts (hd : Direction d) (hD : Generates Y d D) (x y : Y.X) :
    pair S x (D y) = - pair S (D x) y := by
  have he (t) : (d t)⁻¹ = d (-t) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← hd.add,add_neg_cancel,hd.zero]
  have hf (t) : pair S x (Y.τ (d t).val y) =
      conj (pair S y (Y.τ (d (-t)).val x)) := by
    rw [pair_symm,SiegelBarrier.adjoint,he]
  have hx : HasDerivAt (fun t ↦ pair S y (Y.τ (d (-t)).val x)) (-pair S y (D x)) 0 := by
    have h := (hD x (testAt S y)).scomp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg
      (show (0:ℝ) = -0 from (neg_zero).symm)
    rw [neg_one_smul] at h
    exact h
  have hy : HasDerivAt (fun t ↦ pair S x (Y.τ (d t).val y)) (pair S x (D y)) 0 :=
    hD y (testAt S x)
  simp_rw [hf] at hy
  rw [hy.unique (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 hx),pair_symm S (D x)]
  exact map_neg (starRingEnd ℂ) _
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
