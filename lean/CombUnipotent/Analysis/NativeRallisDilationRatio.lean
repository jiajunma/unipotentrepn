import CombUnipotent.Analysis.NativeRallisDilationScale
import CombUnipotent.Analysis.NativeRallisDilationEntries

/-! # Exact determinant and block identities for a moved compact point -/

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


open SiegelCharacter (determinant)

def back (u : F.Coordinates k) (n : ℕ) : u.frame.native.large := ((stretch u) ^ n)⁻¹

def ratio (n : ℕ) (p : u.frame.native.large) : ℝ :=
  ‖determinant u.frame.native p‖ / ‖determinant u.frame.native (back u n)‖

theorem ratio_pos (n : ℕ) (p : u.frame.native.large) : 0 < ratio n p :=
  div_pos (norm_pos_iff.mpr ((Group.isUnit _).map _).ne_zero)
    (norm_pos_iff.mpr ((Group.isUnit _).map _).ne_zero)

def Factors (n : ℕ) (p : u.frame.native.large) (x y : R.native.K) :=
  x.val * (back u n).val = p.val * y.val

variable (e : (ι → ℂ) ≃ₗ[ℂ] u.frame.native.X)

def middle (n : ℕ) (p : u.frame.native.large) :=
  ((2:ℂ)^n)⁻¹ • (graph e).action p⁻¹

include e in
theorem determinant_back (n : ℕ) :
    determinant u.frame.native (back u n)⁻¹ = ((2:ℂ)^n) ^ Fintype.card ι := by
  have h := (block_stretch e n 1).1
  rw [one_mul,top_one] at h
  change top e (back u n).val = _ at h
  rw [top_parabolic] at h
  refine ((graph e).det ((back u n)⁻¹)).symm.trans ?_
  rw [h,Matrix.det_smul,Matrix.det_one,mul_one]

theorem middle_det (n : ℕ) (p : u.frame.native.large) :
    ‖(middle e n p).det‖ * ratio n p = 1 := by
  unfold middle ratio
  rw [Matrix.det_smul,inv_pow,← determinant_back e,(graph e).det]
  let d := determinant u.frame.native
  let b := back u n
  change ‖(d b⁻¹)⁻¹ * d p⁻¹‖ * (‖d p‖ / ‖d b‖) = 1
  have h (z) : d z⁻¹ = (d z)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,inv_mul_cancel,map_one]
  have hn (z) : ‖d z‖ ≠ 0 := norm_ne_zero_iff.mpr ((Group.isUnit z).map d).ne_zero
  rw [h b,h p,inv_inv,norm_mul,norm_inv]
  field_simp [hn]

variable {n : ℕ} {p : u.frame.native.large} {x y : R.native.K}

theorem blocks (h : Factors n p x y) :
    top e y.val * middle e n p = top e x.val ∧
    bottom e y.val * middle e n p = ((2:ℂ)^n)⁻¹ ^ 2 • bottom e x.val := by
  obtain ⟨ha,hb⟩ := block_stretch e n x.val
  change x.val * ((stretch u).val ^ n)⁻¹ = p.val * y.val at h
  rw [h] at ha hb
  unfold top at ha
  unfold bottom at hb
  rw [SiegelGraph.Frame.product] at ha hb
  unfold middle top bottom
  rw [Matrix.mul_smul,Matrix.mul_smul,ha,hb,inv_smul_smul₀ (by positivity : (2:ℂ)^n ≠ 0),
    smul_smul,pow_two]
  exact ⟨rfl,rfl⟩

theorem height_move (h : Factors n p x y) : height e y = ratio n p * height e x := by
  unfold height
  rw [← (blocks e h).1, Matrix.det_mul,norm_mul, mul_comm (ratio n p),mul_assoc,middle_det,mul_one]

end DilationCoordinates
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
