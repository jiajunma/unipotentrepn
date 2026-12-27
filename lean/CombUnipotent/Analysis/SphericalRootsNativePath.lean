import CombUnipotent.Analysis.SphericalRootsNativeAxis

/-! # Native contracting charts from the positive tangent exponential -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Polar Polar.Lie Polar.Tangent NormedSpace
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {m n : ℕ} {H : Seed C R}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  (Q : Lie.Basis H m) (hn : M.Native) (o : Order R n)

def positive (m : ℕ) (o : Order R n) : Coord n →ₗ[ℝ] Space R m where
  toFun x
    | .inl (.inl (.inr i)) => x (o.symm i)
    | _ => 0
  map_add' x y := by
    ext i
    rcases i with (((i|i)|i)|i) <;> simp
  map_smul' c x := by
    ext i
    rcases i with (((i|i)|i)|i) <;> simp

theorem positive_weight (t : Coord R.rank) (x : Coord n) :
    action R m t (positive m o x) = positive m o (dilate (w o t) x) := by
  ext i
  rcases i with (((i|i)|i)|i) <;> simp [action,positive,dilate,w]

def exponential (w : Space R m) : G :=
  M.rep.symm ⟨exEquiv (matrices C) (Q.e w).val,ex_real (matrices C) (Q.e w).property⟩

theorem exp_matrix (v : Space R m) :
    mat M (exponential M Q v) = exp (Q.embed v) := by
  change matrices C ((M.rep (M.rep.symm _)).val.toLinearMap) = _
  rw [M.rep.apply_symm_apply]
  exact ex_map (matrices C) (Q.e v).val

include hn in
theorem exp_cont : Continuous (exponential M Q) := by
  apply hn.continuous_iff.mpr
  have hh : M.matrix ∘ exponential M Q = exp ∘ Q.embed := funext (exp_matrix M Q)
  rw [hh]
  exact smooth_exp.continuous.comp Q.embed.continuous_of_finiteDimensional

theorem exp_zero : exponential M Q 0 = 1 := by
  apply mat_injective M
  rw [exp_matrix,map_zero,NormedSpace.exp_zero,map_one]

theorem lift_exp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
    (x y z : B) (h : x*y = y*z) : exp x * y = y * exp z := by
  refine exp_compare (LinearMap.mulRight ℝ y) (LinearMap.mulLeft ℝ y) x z fun i ↦ ?_
  change x^i * y = y * z^i
  induction i with
  | zero => rw [pow_zero,pow_zero,mul_one,one_mul]
  | succ i ih => rw [pow_succ',pow_succ',mul_assoc,ih,← mul_assoc,h,mul_assoc]

include hn in
theorem exp_scale (t : Coord R.rank) (v : Space R m) :
    (H.radial M t)⁻¹ * exponential M Q v * H.radial M t =
      exponential M Q (action R m t v) := by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  apply mat_injective M
  rw [map_mul,map_mul,exp_matrix,exp_matrix]
  exact lift_exp _ _ _ (Q.scales M hn t v)

def derivative := (Q.embed.comp (positive m o)).toContinuousLinearMap

theorem strict :
    HasStrictFDerivAt (mat M ∘ exponential M Q ∘ positive m o) (derivative Q o) 0 := by
  have he : mat M ∘ exponential M Q ∘ positive m o = exp ∘ derivative Q o :=
    funext fun _ ↦ exp_matrix M Q _
  rw [he]
  have hd : HasStrictFDerivAt exp (1 : Mat V →L[ℝ] Mat V) (derivative Q o 0) := by
    rw [map_zero]
    exact smooth_exp.contDiffAt.hasStrictFDerivAt hasFDerivAt_exp_zero one_ne_zero
  exact hd.comp (f := ⇑(derivative Q o)) 0 (derivative Q o).hasStrictFDerivAt

def path : RootPath (realization M H Q hn) o where
  u := exponential M Q ∘ positive m o
  cont := (exp_cont M Q hn).comp (positive m o).continuous_of_finiteDimensional
  zero := by rw [Function.comp_apply,map_zero,exp_zero]
  scale t x := by
    change (H.radial M t)⁻¹ * exponential M Q (positive m o x) * H.radial M t =
      exponential M Q (positive m o _)
    rw [exp_scale M Q hn,positive_weight]
  D := derivative Q o
  deriv := strict M Q o
  basis := ContinuousLinearEquiv.refl _ _
  frame x i := by
    change (Q.frame M hn).read ((Q.frame M hn).Φ (positive m o x))
      (.inl (.inl (.inr (o i)))) = x i
    rw [Tangent.Frame.read_apply]
    simp [positive]

def adapted [CompactSpace M.compact]
    (ho : Directions.Orthogonal (Q.frame M hn)) :
    Adapted (realization M H Q hn) M.compact where
  compact k := k.property
  orthogonal := ho
  arc := (Q.frame M hn).arc (Q.exponentiates M hn) _ (right_compact R m)
  radial := (Q.frame M hn).radial_of_exp (Q.isAxis M hn) (Q.scales M hn)

end BMSZ.Analysis.Positive.ClassicalRoots.Native
