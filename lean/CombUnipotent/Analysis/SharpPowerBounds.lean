import CombUnipotent.Analysis.SharpNativePower

/-! # Pointwise bounds for the compact principal-series multiplier -/

noncomputable section
namespace BMSZ.Analysis.Sharp
open RootDensity Polar MeasureTheory
open Real (exp exp_pos exp_add exp_le_exp)
open scoped Classical

open BMSZ.Analysis.Positive BMSZ.Analysis.Positive.ClassicalRoots
open SectionTen.InductionStep Principal.Model
variable (A : ClassicalGroup) {s : ℝ}

def order (A : ClassicalGroup) (s : ℝ) := (s-1) * A.sig.kind.nu A.sig.dim

def cost (A : ClassicalGroup) (s : ℝ) (t : Coord A.sig.rank) :=
  exp (-A.sig.kind.alpha * order A s * mass t)

def majorant (A : ClassicalGroup) (s : ℝ) (t : Coord A.sig.rank) :=
  cost A s t * A.native.profile t

def massRate (A : ClassicalGroup) (t : Coord A.sig.rank) :=
  A.sig.kind.alpha * A.sig.kind.nu A.sig.dim * mass t

def multiplierAt (A : ClassicalGroup) (s : ℝ) (x : A.G) (k : compactPart A) :=
  multiplier (nativePicture A) s (k * A.native.cover.proj x)

theorem log_lower (x : A.G) (k : compactPart A) :
    -massRate A (A.native.coord x) ≤ Real.log ((nativePicture A).j (k*A.native.cover.proj x)) := by
  have h := (Real.le_log_iff_exp_le ((nativePicture A).pos _)).mpr (native_lower A x k)
  unfold massRate
  unfold rho at h
  linarith [mul_nonneg A.sig.kind.beta_pos.le (moment_nonneg (A.native.coord x))]

theorem multiplier_lower (hs : 0 ≤ s) (x : A.G) (k : compactPart A) :
    exp (-A.sig.kind.alpha * (order A s + A.sig.kind.nu A.sig.dim) * mass (A.native.coord x)) ≤
    multiplierAt A s x k := by
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (log_lower A x k) hs
  unfold massRate at h
  unfold order
  linarith only [h]

theorem multiplier_upper (hs : s ≤ 1) (x : A.G) (k : compactPart A) :
    multiplierAt A s x k ≤ cost A s (A.native.coord x) *
      (nativePicture A).j (k*A.native.cover.proj x) := by
  let y := (nativePicture A).j (k*A.native.cover.proj x)
  change exp (s*Real.log y) ≤ cost _ _ _ * y
  have hy : 0 < y := (nativePicture A).pos _
  conv_rhs => rhs; rw [← Real.exp_log hy]
  rw [cost,← exp_add]
  apply exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (log_lower A x k) (sub_nonneg.mpr hs)
  unfold massRate at h
  unfold order y
  linarith only [h]

theorem majorant_bounded (s : ℝ) :
    IsBounded A.sig.kind.mult (order A s) A.native.profile (majorant A s) := by
  let H := A.native.hc
  have hm : 0 ≤ A.sig.kind.mult := by
    have h := A.sig.kind.alpha_pos
    unfold Kind.alpha at h
    linarith
  refine (isBounded_iff hm H).mpr ⟨H.C,H.k,H.hC,fun t ↦ ?_⟩
  refine (mul_le_mul_of_nonneg_left (H.upper t) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_add,growth,sub_eq_add_neg]
  rfl

end BMSZ.Analysis.Sharp
