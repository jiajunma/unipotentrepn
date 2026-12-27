import CombUnipotent.Analysis.SphericalRootsRows

/-! # First variation on a compact component -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V}
  {G : Type*} [Group G] [TopologicalSpace G] (M : C.MatrixModel G)
  {t q : Coord R.rank}

theorem turn_mul (g u : G) (X : Module.End ℂ V) :
    turn M (g*u) X = turn M u (turn M g X) := by
  change op M (g*u)⁻¹ * X * op M (g*u) =
    op M u⁻¹ * (op M g⁻¹ * X * op M g) * op M u
  simp only [mul_inv_rev,map_mul,mul_assoc]

theorem turn_one (X : Module.End ℂ V) : turn M 1 X = X := by
  change op M (1:G)⁻¹ * X * op M 1 = X
  rw [inv_one,map_one,one_mul,mul_one]

theorem turn_real (k : M.compact) (hX : X ∈ real C) : turn M k X ∈ real C :=
  conjugate M k hX

theorem turn_split (k : M.compact) (hX : X ∈ noncompact C) :
    turn M k X ∈ noncompact C := by
  have he (u : M.compact) : C.theta (op M u) = op M u :=
    (theta_eq _).mpr ((M.mem_compact u).mp u.property).2
  have hi : C.theta (op M (k:G)⁻¹) = op M (k:G)⁻¹ := he k⁻¹
  refine ⟨turn_real M k hX.1,?_⟩
  change C.theta (op M (k:G)⁻¹ * X * op M k) = -(op M (k:G)⁻¹ * X * op M k)
  rw [C.theta_mul,C.theta_mul,hi,he,hX.2,mul_neg,neg_mul]

theorem turn_metric (k : M.compact) (X Y : Module.End ℂ V) :
    hs C R (turn M k X) (turn M k Y) = hs C R X Y := hs_conj M k X Y

variable [FiniteDimensional ℂ V] (hY : Y ∈ real C) (ht : C.theta Y = Y)

theorem turn_mat (g : G) (X : Module.End ℂ V) :
    matrices C (turn M g X) = mat M g⁻¹ * matrices C X * mat M g := by
  change matrices C (op M g⁻¹ * X * op M g) = _
  rw [map_mul,map_mul]
  rfl

open NormedSpace in
def arc (hY : Y ∈ real C) (ht : C.theta Y = Y) (s : ℝ) : M.compact :=
  Classical.choose (exp_mem M ((real C).smul_mem s hY)
    (by rw [LinearMap.map_smul_of_tower,ht]))

theorem arc_mat (s : ℝ) :
    mat M (arc M hY ht s) = NormedSpace.exp (s • matrices C Y) := by
  rw [← map_smul]
  exact Classical.choose_spec (exp_mem M ((real C).smul_mem s hY)
    (by rw [LinearMap.map_smul_of_tower,ht]))

theorem arc_inv (s : ℝ) :
    mat M ((arc M hY ht s:G)⁻¹) = NormedSpace.exp (s • (-matrices C Y)) := by
  rw [smul_neg]
  have he : mat M (arc M hY ht s) * NormedSpace.exp (-(s • matrices C Y)) = 1 := by
    rw [arc_mat]
    exact Tangent.exp_inv _
  rw [← mul_one (mat M _),← he,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem arc_zero : (arc M hY ht 0:G) = 1 := by
  apply mat_injective M
  rw [arc_mat,zero_smul,NormedSpace.exp_zero,map_one]

theorem arc_cont (hn : M.Native) : Continuous (fun s ↦ (arc M hY ht s:G)) := by
  apply hn.continuous_iff.mpr
  change Continuous (fun s ↦ mat M (arc M hY ht s))
  simp only [arc_mat]
  exact Tangent.smooth_exp.continuous.comp (continuous_id.smul continuous_const)

open NormedSpace in
theorem variation (A : Mat V) : HasDerivAt (fun s : ℝ ↦ exp (s • A)) A 0 := by
  have hh : HasFDerivAt NormedSpace.exp (1 : Mat V →L[ℝ] Mat V) ((0:ℝ) • A) := by
    rw [zero_smul]
    exact hasFDerivAt_exp_zero
  simpa only [one_smul] using!
    hh.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id' (0:ℝ)).smul_const A)

theorem turn_derivative (X : Module.End ℂ V) :
    HasDerivAt (fun s ↦ matrices C (turn M (arc M hY ht s) X))
      (matrices C (X*Y-Y*X)) 0 := by
  simp only [turn_mat,arc_mat,arc_inv]
  have hd := ((variation (-matrices C Y)).mul_const (matrices C X)).mul (variation (matrices C Y))
  simpa only [zero_smul,NormedSpace.exp_zero,neg_mul,mul_one,one_mul,neg_add_eq_sub,
    Pi.mul_def,map_sub,map_mul] using! hd


end BMSZ.Analysis.Positive.ClassicalRoots.Native
