import CombUnipotent.Analysis.NativeRallisSpectrumEigen
import CombUnipotent.Analysis.NativeRallisSpectrumRotation

/-! # Compact highest vectors realize every required frequency -/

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

open Tube Fischer Fischer.Skew Fischer.Skew.Compact
open scoped Matrix
open Complex (I)
variable {n : ℕ}

namespace Circles
variable (r : Point (Fin n))

variable (e : GradeBasis R n) (hc : s = .Cstar) (hψ : u.frame.native.Natural ψ)

theorem velocity {d : ℝ → R.native.K} (ht : ∀ t, e.rotation u (d t) = turn r t)
    {D : Y.X →L[ℂ] Y.X} (hD : Generates Y d D) {w : Fin n → ℤ}
    {a : ℤ} {p : Polynomials n} (hp : Fischer.Skew.Compact.Model p (liftWeight w a)) :
    D ((e.picture S hc hψ).embed false a p) =
      frequencyAt w r.1 • (e.picture S hc hψ).embed false a p := by
  let T := (e.picture S hc hψ).embed false a
  apply S.inj
  ext1 k
  let L := (ContinuousMap.evalCLM ℂ k).comp S.compact
  change L (D (T p)) = L (frequencyAt w r.1 • T p)
  rw [map_smul,smul_eq_mul]
  apply (hD (T p) L).unique
  have ht' (t) : L (Y.τ (d t).val (T p)) =
      (turn r t).det ^ (-a - (n:ℤ)) * L (T (Motion.apply (Motion.tensor (turn r t)) p)) := by
    unfold T
    rw [pull r e u S hc hψ _ _ (ht t),map_smul,smul_eq_mul]
  simp only [ht']
  exact weight_derivative r hp (L.toLinearMap.comp T)

theorem modes (hR : R.CoverData) :
    Modes S (e.picture S hc hψ) (e.compactTypes S hc hψ) := by
  choose d hd ht using fun i : Fin n ↦ rotated_line (i,false) e u hR
  choose A hA using fun i ↦ generator S hψ.continuous (hd i)
  refine ⟨d,A,hd,hA,fun w hw i ↦ ?_⟩
  obtain ⟨a,p,hp⟩ := Fischer.Skew.Compact.representative hw
  obtain ⟨h,h'⟩ := (e.compactTypes S hc hψ).vector false w hw a p hp
  exact ⟨_,h,h',velocity S (i,false) e hc hψ (ht i) (hA i) hp⟩

end Circles
end ScalarSpectrum
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
