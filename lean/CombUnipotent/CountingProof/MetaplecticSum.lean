import CombUnipotent.CountingProof.SymplecticBlocks
import CombUnipotent.CountingProof.FrameCompatibility

/-! # The product of metaplectic sheets

Both the squared coordinate and the normalized multiplier factor
under direct sum. The two central involutions have the same image.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

variable {m n : ℕ}

def joined (x : Mp m × Mp n) : Mp (m+n) where
  point := sympSum m n (x.1.point, x.2.point)
  value := x.1.value * x.2.value
  square := by
    rw [mul_pow, x.1.square, x.2.square]
    exact (base_sum x.1.point.val x.2.point.val).symm

theorem joined_mul (x y : Mp m × Mp n) : joined (x * y) = joined x * joined y := by
  apply half_ext
  · exact map_mul (sympSum m n) (x.1.point, x.2.point) (y.1.point, y.2.point)
  · change (x.1 * y.1).value * (x.2 * y.2).value =
      x.1.value * x.2.value * (y.1.value * y.2.value) *
        multiplier (unitarySum m n (x.1.point.val, x.2.point.val))
          (unitarySum m n (y.1.point.val, y.2.point.val))
    have hm : multiplier (unitarySum m n (x.1.point.val, x.2.point.val))
        (unitarySum m n (y.1.point.val, y.2.point.val)) =
        multiplier x.1.point.val y.1.point.val * multiplier x.2.point.val y.2.point.val :=
      multiplier_sum _ _ _ _
    rw [value_mul, value_mul, hm]
    dsimp only [project, MonoidHom.coe_mk, OneHom.coe_mk]
    ring

def mpSum (m n : ℕ) : Mp m × Mp n →* Mp (m+n) where
  toFun := joined
  map_one' := half_ext (map_one (sympSum m n)) (one_mul _)
  map_mul' := joined_mul

theorem merge_projection (x : Mp m × Mp n) :
    project (symp (m+n)) (mpSum m n x) =
      sympSum m n (project (symp m) x.1, project (symp n) x.2) := rfl

theorem merge_value (x : Mp m × Mp n) :
    (mpSum m n x).value = x.1.value * x.2.value := rfl

theorem merge_first_sign (m n : ℕ) :
    mpSum m n (centralSign (symp m), 1) = centralSign (symp (m+n)) :=
  half_ext (map_one (sympSum m n)) (mul_one _)

theorem merge_last_sign (m n : ℕ) :
    mpSum m n (1, centralSign (symp n)) = centralSign (symp (m+n)) :=
  half_ext (map_one (sympSum m n)) (one_mul _)

theorem merge_signs (m n : ℕ) :
    mpSum m n (centralSign (symp m), centralSign (symp n)) = 1 :=
  half_ext (map_one (sympSum m n)) (show (-1 : ℂ) * -1 = 1 by norm_num)

end BMSZ.Counting.Metaplectic
