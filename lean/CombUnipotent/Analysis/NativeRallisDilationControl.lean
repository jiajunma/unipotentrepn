import CombUnipotent.Analysis.NativeRallisDilationTest

/-! # Both orientations of a determinant exponent on the same scalar flag -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open RootDensity Symplectic StarExact StarExact.Dilation QuotientDual
open Filter Topology MeasureTheory
open scoped Classical


attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv

variable {R : ClassicalGroup}
open StarExact.IntegralTests Orbit Orbit.SYD Orbit.MYD _root_.ILS _root_.ACResult
open OpenCell OpenCell.Compact Family Theory.GoodIntegral
open BMSZ.Analysis.SectionTen.Moment Moment.Cycle.Stabilizer.FamilyBounds

open Theory Theory.SiegelLength Theory.SiegelSeed
open scoped Matrix
namespace DilationCoordinates

variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Signs}
  {F : Family A U R s xs q} {k : Cases s xs} {u : F.Coordinates k}
  {ι : Type} [Fintype ι] [DecidableEq ι]

open Diagonal.Forms

variable {ψ : u.frame.native.large →* ℂ} {t : ℝ}

/-- The phase of the normalized contragredient character. -/
structure FixedPhase (ψ : u.frame.native.large →* ℂ) : Prop where
  continuous : Continuous ψ
  phase : ∀ p, Fourth (u.frame.native.char (reciprocal ψ) p)

/-- Only the phase and the real power of the determinant ratio enter
the two moment estimates. -/
structure PowerControl (ψ : u.frame.native.large →* ℂ) (t : ℝ) : Prop extends FixedPhase ψ where
  size : ∀ n p, ‖dualRatio ψ n p‖ = ratio n p ^ t

theorem FixedPhase.fourth (h : FixedPhase ψ) (n : ℕ) (p : u.frame.native.large) :
    Fourth (dualRatio ψ n p) := (h.phase p).div (h.phase _)

theorem FixedPhase.on_wall (h : FixedPhase ψ) {Y' : Sections R}
    (B' : ScalarSection u (reciprocal ψ) Y') {b : Y'.X}
    (hb : B'.compact b 1 = 1) (m : wall u) : (B'.compact b m.val)^4 = 1 := by
  have he := covariant B' b m 1
  rw [hb,mul_one,mul_one] at he
  have hf : Fourth (restricted (reciprocal ψ) m) :=
    h.phase (R.native.K.subtype.subgroupComap u.frame.native.large m)
  unfold Fourth at hf
  rw [he,hf,restricted_unit (ψ := reciprocal ψ) (h.continuous.comp continuous_inv),
    Complex.ofReal_one,one_pow]

theorem fixed_phase (hψ : u.frame.native.Natural ψ) : FixedPhase ψ :=
  ⟨hψ.continuous,power_dual hψ⟩

theorem double_reciprocal (ψ : u.frame.native.large →* ℂ) :
    reciprocal (reciprocal ψ) = ψ := by
  ext p
  rw [reciprocal_apply,reciprocal_apply,inv_inv]

variable {v : MarkedCycle} (hs : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  (hψ : u.frame.native.Natural ψ)
include hs hv hψ

theorem power_control : PowerControl ψ (dualPower s xs) :=
  ⟨fixed_phase hψ,dualRatio_norm hs hv hψ⟩

theorem opposite_power_control : PowerControl (reciprocal ψ) ((xs.sum : ℝ)/2) := by
  refine ⟨⟨hψ.continuous.comp continuous_inv,fun p ↦ ?_⟩,fun n p ↦ ?_⟩
  · rw [double_reciprocal,NativePlane.char,
      u.frame.native.forms.induce_apply _ _ _ u.frame.native.paper]
    exact (Fourth.real (by rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)])).mul
      (power_character hψ p)
  rw [dualRatio,double_reciprocal,norm_div,SiegelCharacter.weight _ hs hv hψ,
    SiegelCharacter.weight _ hs hv hψ,ratio,Real.div_rpow (norm_nonneg _) (norm_nonneg _)]

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
