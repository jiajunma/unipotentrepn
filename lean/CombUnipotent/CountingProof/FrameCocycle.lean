import CombUnipotent.CountingProof.FrameRoot

/-! # The normalized square-root cocycle

Both sides of the product identity have the same square on every frame.
Their signs agree at the initial frame of each contraction, so they agree
at the given frame. This fixes the multiplier without a branch of the
complex logarithm.
-/

noncomputable section

namespace BMSZ.Counting.Metaplectic
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix
open BMSZ.Counting.Standard.UnitaryBlocks
open scoped ComplexConjugate unitInterval

variable {s : GroupLabel}

theorem ratio_cocycle (g h : group s) (X : Frame s) :
    ratio (g*h) X * ratio g (move h (origin s)) =
      ratio g (move h X) * ratio h X := by
  unfold ratio base
  rw [factor_mul, factor_mul]
  field_simp [factor_ne]

theorem root_cocycle (g h : group s) (X : Frame s) :
    root (g*h) X * root g (move h (origin s)) =
      root g (move h X) * root h X := by
  let f (t : I) := root (g*h) (shrink t X) * root g (move h (origin s))
  let k (t : I) := root g (move h (shrink t X)) * root h (shrink t X)
  have hc : Continuous fun t : I ↦ shrink t X := shrink_cont continuous_id continuous_const
  have he : f = k := by
    refine roots_unique ((root_cont continuous_const hc).mul continuous_const)
      ((root_cont continuous_const (move_cont continuous_const hc)).mul
        (root_cont continuous_const hc))
      (fun _ ↦ mul_ne_zero (root_ne _ _) (root_ne _ _)) ?_ 0 ?_
    · intro t
      unfold f k
      simp only [mul_pow, root_square]
      exact ratio_cocycle g h (shrink t X)
    · unfold f k
      rw [shrink_zero, move_change, root_change, root_change, root_change, root_origin,
        root_origin, one_mul, mul_one]
  simpa only [f, k, shrink_one] using congrFun he 1

def multiplier (g h : group s) : ℂ := root g (move h (origin s))

theorem multiplier_ne (g h : group s) : multiplier g h ≠ 0 := root_ne _ _

theorem multiplier_one (g : group s) : multiplier g 1 = 1 := by
  rw [multiplier, move_one, root_origin]

theorem one_multiplier (g : group s) : multiplier 1 g = 1 := root_one _

theorem multiplier_identity (g h k : group s) :
    multiplier g h * multiplier (g*h) k = multiplier h k * multiplier g (h*k) := by
  unfold multiplier
  rw [mul_comm, root_cocycle, move_mul, mul_comm]

theorem base_mul (g h : group s) :
    base (g*h) = base g * base h * multiplier g h ^ 2 := by
  rw [multiplier, root_square]
  change factor (g*h) _ = _
  rw [factor_mul]
  unfold base
  field_simp [factor_ne]

theorem multiplier_cont {E : Type*} [TopologicalSpace E] {g h : E → group s}
    (hg : Continuous g) (hh : Continuous h) : Continuous fun u ↦ multiplier (g u) (h u) :=
  root_cont hg (move_cont hh continuous_const)

end BMSZ.Counting.Metaplectic
