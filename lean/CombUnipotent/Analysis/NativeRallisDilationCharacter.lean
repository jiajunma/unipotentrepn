import CombUnipotent.Theory.SiegelCharacterPairing
import CombUnipotent.Theory.SiegelCharacterStar
import CombUnipotent.Analysis.NativeRallisDilationFourth
import CombUnipotent.Analysis.NativeRallisDilationRatio

/-! # Fourth powers and absolute values of the dual characters in all six rows -/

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
open scoped ComplexConjugate
variable {v : MarkedCycle} (hs : Setup s xs q)
  (hv : v ∈ fibreSpan s.dual (DualPart.momentDescent xs (q.1+q.2)) q)
  {ψ : u.frame.native.large →* ℂ} (hψ : u.frame.native.Natural ψ)

def dualPower (s : Kind) (xs : DualPart) := ((xs.sum : ℝ)-4*parameter s)/2

def dualRatio (ψ : u.frame.native.large →* ℂ) (n : ℕ) (p : u.frame.native.large) :=
  u.frame.native.char (reciprocal ψ) p / u.frame.native.char (reciprocal ψ) (back u n)

theorem dual_ne (ψ : u.frame.native.large →* ℂ) (p : u.frame.native.large) :
    u.frame.native.char (reciprocal ψ) p ≠ 0 := ((Group.isUnit p).map _).ne_zero

theorem dualRatio_ne (ψ : u.frame.native.large →* ℂ) (n : ℕ) (p : u.frame.native.large) :
    dualRatio ψ n p ≠ 0 := div_ne_zero (dual_ne _ _) (dual_ne _ _)

include hψ

theorem power_character (p : u.frame.native.large) : Fourth (ψ p) := by
  cases s with
  | B => exact Fourth.root (hψ.power p)
  | D =>
    have h : ψ p ^ 2 = 1 := hψ.power p
    apply Fourth.root
    rw [show 4 = 2*2 from rfl,pow_mul,h,one_pow]
  | C | M =>
    have h : ψ p = 1 := hψ.power p
    exact Fourth.root (by rw [h,one_pow])
  | Cstar => exact Fourth.real (SiegelCharacter.quaternion_real _ (.inl rfl) hψ p)
  | Dstar => exact Fourth.real (SiegelCharacter.quaternion_real _ (.inr rfl) hψ p)

theorem power_dual (p : u.frame.native.large) :
    Fourth (u.frame.native.char (reciprocal ψ) p) := by
  rw [NativePlane.char,u.frame.native.forms.induce_apply _ _ _ u.frame.native.paper,
    reciprocal_apply]
  exact (Fourth.real (by rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)])).mul
    (power_character hψ p).inv

theorem dualRatio_fourth (n : ℕ) (p : u.frame.native.large) : Fourth (dualRatio ψ n p) :=
  (power_dual hψ p).div (power_dual hψ _)

include hs hv in
theorem dualRatio_norm (n : ℕ) (p : u.frame.native.large) :
    ‖dualRatio ψ n p‖ = ratio n p ^ dualPower s xs := by
  rw [dualRatio,norm_div,SiegelCharacter.dual_weight _ hs hv hψ,
    SiegelCharacter.dual_weight _ hs hv hψ,ratio,Real.div_rpow (norm_nonneg _) (norm_nonneg _)]
  rfl

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
