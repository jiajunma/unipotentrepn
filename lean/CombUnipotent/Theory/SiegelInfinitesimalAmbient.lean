import CombUnipotent.Theory.SiegelPolynomialExtension

/-! # Holomorphic differentiation on both sides of a matrix -/

noncomputable section

namespace BMSZ.Theory.SiegelInfinitesimal
open scoped Matrix Matrix.Norms.Operator Classical ComplexConjugate
open Module MeasureTheory SiegelGenerator SiegelProper SiegelJet
open SiegelPolynomial SiegelHighest
open scoped ContDiff

variable {m n : ℕ} {b : Bool} {Q : Form (Fin m) b}
  {f g : H Q → ℂ}

variable {P : Mat m → ℂ} {X Y Z : Mat m}

/-- The flag records whether the generator multiplies Z on the right. -/
def motion (s : Bool) (X : Mat m) : End ℂ (Mat m) :=
  if s then LinearMap.mulRight ℂ X else LinearMap.mulLeft ℂ X

def δ (s : Bool) (X : Mat m) (P : Mat m → ℂ) (Z : Mat m) : ℂ :=
  fderiv ℂ P Z (motion s X Z)

theorem regular (s : Bool) (X : Mat m) (hp : ContDiff ℂ ∞ P) :
    ContDiff ℂ ∞ (δ s X P) :=
  (hp.fderiv_right (m := ∞) (by simp)).clm_apply (LinearMap.toContinuousLinearMap (motion s X)).contDiff

theorem second (s t : Bool) (X Y Z : Mat m) (hp : ContDiff ℂ ∞ P) :
    δ s X (δ t Y P) Z =
      fderiv ℂ P Z (motion t Y (motion s X Z)) +
      fderiv ℂ (fderiv ℂ P) Z (motion s X Z) (motion t Y Z) := by
  have hd := ((hp.fderiv_right (m := ∞) (by simp)).differentiable (by simp) Z).hasFDerivAt
  exact DFunLike.congr_fun (hd.clm_apply (LinearMap.toContinuousLinearMap (motion t Y)).hasFDerivAt).fderiv
    (motion s X Z)

theorem cancel (s t : Bool) (X Y Z : Mat m) (hp : ContDiff ℂ ∞ P) :
    δ s X (δ t Y P) Z - δ t Y (δ s X P) Z =
      fderiv ℂ P Z (motion t Y (motion s X Z) - motion s X (motion t Y Z)) := by
  have hs : IsSymmSndFDerivAt ℂ P Z := hp.contDiffAt.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
  rw [second s t X Y Z hp,second t s Y X Z hp]
  erw [hs.eq (motion s X Z) (motion t Y Z),add_sub_add_right_eq_sub]
  rw [map_sub]

def bracket (s : Bool) (X Y : Mat m) :=
  if s then SiegelHighest.comm X Y else SiegelHighest.comm Y X

theorem lie (s : Bool) (X Y Z : Mat m) (hp : ContDiff ℂ ∞ P) :
    δ s X (δ s Y P) Z - δ s Y (δ s X P) Z = δ s (bracket s X Y) P Z := by
  rw [cancel s s X Y Z hp,δ]
  congr 1
  cases s
  · change Y * (X*Z) - X * (Y*Z) = (Y*X-X*Y)*Z
    rw [sub_mul,mul_assoc,mul_assoc]
  change Z * X * Y - Z * Y * X = Z*(X*Y-Y*X)
  rw [mul_sub,mul_assoc,mul_assoc]

theorem commute (X Y Z : Mat m) (hp : ContDiff ℂ ∞ P) :
    δ true X (δ false Y P) Z = δ false Y (δ true X P) Z := by
  apply sub_eq_zero.mp
  rw [cancel _ _ _ _ _ hp]
  change fderiv ℂ P Z (Y * (Z*X) - (Y*Z)*X) = 0
  rw [mul_assoc,sub_self,map_zero]

end BMSZ.Theory.SiegelInfinitesimal
