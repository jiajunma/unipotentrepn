import CombUnipotent.Analysis.NativeRallisDilationPush

/-! # Moving an absolute integral to the original compact vector -/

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
  (B : ScalarSection u ψ Y) (y : Y.X)

def scaled (n : ℕ) : C(R.native.K,ℂ) :=
  (gamma ψ n)⁻¹ • B.compact (Y.τ ((stretch u).val^n) y)

theorem scaled_value (n : ℕ) (z : R.native.K) :
    scaled B y n z = B.compact (Y.τ ((stretch u).val^n) y) z / gamma ψ n :=
  (div_eq_inv_mul _ _).symm

theorem shift_back (n : ℕ) (z : R.native.K) (p : u.frame.native.large)
    (z' : R.native.K) (h : Factors n p z z') :
    B.compact y z = u.frame.native.char ψ p *
      B.compact (Y.τ ((stretch u).val^n) y) z' := by
  have he := SiegelCharacter.compact_translate B (r := z) (b := z') (t := p)
    (g := (back u n).val) h (Y.τ ((stretch u).val^n) y)
  have ht : Y.τ (back u n).val (Y.τ ((stretch u).val^n) y) = y := by
    change (Y.τ (((stretch u).val^n)⁻¹) * Y.τ ((stretch u).val^n)) y = _
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  rwa [ht] at he

theorem shifted (n : ℕ) (z : R.native.K) (p : u.frame.native.large)
    (z' : R.native.K) (h : Factors n p z z') {a : ℝ} (ha : 0 < a)
    (he : u.frame.native.char ψ p * u.frame.native.char (reciprocal ψ) p = (a:ℂ)) :
    a * ‖scaled B y n z'‖ = ‖dualRatio ψ n p‖ * ‖B.compact y z‖ := by
  have h' := congrArg norm he
  rw [Complex.norm_of_nonneg ha.le,norm_mul] at h'
  rw [← h',scaled_value,shift_back B y n z p z' h,dualRatio,gamma,norm_mul,norm_div,norm_div]
  ring

theorem abs_bound (hc : Continuous ψ) (n : ℕ) (d : R.native.K → ℝ)
    (hd : Continuous d) (hp : ∀ x, 0 ≤ d x) {a : ℝ}
    (hb : ∀ p x z, Factors n p x z → ‖dualRatio ψ n p‖ * ‖B.compact y x‖ * d z ≤ a) :
    (∫ x, ‖scaled B y n x‖ * d x ∂R.dk) ≤ a * R.dk.real Set.univ := by
  obtain ⟨b,t,h⟩ := SiegelCharacter.jacobian u.frame.native hc (back u n).val
  apply push_bound b (((scaled B y n).continuous.norm.mul hd).measurable)
    (fun x ↦ mul_nonneg (norm_nonneg _) (hp _))
  intro x
  have ht : Factors n (t x) x (b.move x) := (h x).1
  rw [Pi.mul_apply,← mul_assoc,shifted B y n _ _ _ ht (b.pos x) (h x).2]
  exact hb _ _ _ ht

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
