import CombUnipotent.Analysis.NativeRallisDilationSeed
import CombUnipotent.Analysis.NativeRallisDilationPowers

/-! # The normalized dual test in the compact scalar picture -/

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
variable {ψ : u.frame.native.large →* ℂ} {Y Y' : Sections R}
  (B' : ScalarSection u (reciprocal ψ) Y') (b : Y'.X) (f : C(R.native.K,ℂ))

def gamma (ψ : u.frame.native.large →* ℂ) (n : ℕ) :=
  u.frame.native.char (reciprocal ψ) (back u n)

theorem gamma_ne (ψ : u.frame.native.large →* ℂ) (n : ℕ) : gamma ψ n ≠ 0 :=
  dual_ne ψ _

theorem factors_exist (n : ℕ) (x : R.native.K) :
    ∃ (p : u.frame.native.large) (y : R.native.K), Factors n p x y :=
  u.frame.native.decompose (x.val * (back u n).val)

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

def test (m n : ℕ) (x : R.native.K) :=
  f x * ((height e x ^ m : ℝ) : ℂ) *
    (B'.compact (Y'.τ (back u n).val b) x / gamma ψ n)

theorem test_cont (m n : ℕ) : Continuous (test B' b f e m n) :=
  (f.continuous.mul ((height_cont e).pow m).ofReal).mul
    ((B'.compact _).continuous.div_const _)

theorem test_fixed (hc : Continuous ψ) (hf : Covariant (restricted ψ) f)
    (m n : ℕ) (a : wall u) (x : R.native.K) :
    test B' b f e m n (a.val*x) = test B' b f e m n x := by
  unfold test
  rw [height_fixed,hf,covariant B' _ a x]
  conv => rhs; lhs; rw [← one_mul (f x),← restricted_mul hc a]
  ring

theorem test_factors (m : ℕ) {n : ℕ} {p : u.frame.native.large} {x y : R.native.K}
    (h : Factors n p x y) : test B' b f e m n x =
      (dualRatio ψ n p * ((height e x ^ m : ℝ) : ℂ)) * (f x * B'.compact b y) := by
  have he : B'.compact (Y'.τ (back u n).val b) x =
      u.frame.native.char (reciprocal ψ) p * B'.compact b y :=
    SiegelCharacter.compact_translate B' (r := x) (b := y) (t := p) h b
  rw [test,he,dualRatio,gamma]
  ring

theorem test_one (hb : B'.compact b 1 = 1) (hf : f 1 = 1) (m n : ℕ) :
    test B' b f e m n 1 = 1 := by
  have h : Factors n (back u n) 1 1 := by
    unfold Factors
    rw [Subgroup.coe_one,mul_one,one_mul]
  rw [test_factors B' b f e m h,dualRatio,div_self (dual_ne _ _),height_one,hf,hb]
  simp

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
