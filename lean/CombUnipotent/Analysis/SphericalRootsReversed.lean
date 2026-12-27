import CombUnipotent.Analysis.SphericalRootsExponential

/-! # Reversing the rank-one Gram decomposition -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  {P : Simple R}
  {i : Fin (Module.finrank ℂ V)} {d : ℝ}
variable (M : C.MatrixModel G) (u : G)

def turn : Module.End ℂ V →ₐ[ℂ] Module.End ℂ V where
  toFun X := op M u⁻¹ * X * op M u
  map_one' := by rw [mul_one,← map_mul,inv_mul_cancel,map_one]
  map_mul' a b := by
    have he : op M u * op M u⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
    simp only [mul_assoc,← mul_assoc (op M u) (op M u⁻¹),he,one_mul]
  map_zero' := by rw [mul_zero,zero_mul]
  map_add' a b := by rw [mul_add,add_mul]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,smul_mul_assoc,mul_one,
        ← map_mul,inv_mul_cancel,map_one]

theorem turn_op (g : G) : turn M u (op M g) = op M (u⁻¹*g*u) := by
  rw [map_mul,map_mul]
  rfl

theorem turn_quad (X Z : Module.End ℂ V) :
    turn M u (quad X Z) = quad (turn M u X) (turn M u Z) := by
  rw [quad,quad,map_add,map_add,map_add,map_one,map_smul,map_mul]

variable [FiniteDimensional ℂ V]
  {M : C.MatrixModel G} {hn : M.Native} {u : M.compact}

theorem turn_scale (hr : Block.Reflects (axis M H hn) P u) (t : Coord R.rank) :
    turn M u (H.scale t) = H.scale (P.reflect t) := by
  rw [← Lie.Basis.op_radial M H,turn_op,mul_assoc,
    (show H.radial M t * u = (u:G) * H.radial M (P.reflect t) from hr t),
    inv_mul_cancel_left,Lie.Basis.op_radial]

theorem Deg.turned (hr : Block.Reflects (axis M H hn) P u) (hx : Deg H P d X) :
    Deg H P (-d) (turn M u X) := by
  intro t
  have he := congrArg (turn M u) (hx (P.reflect t))
  rw [map_mul,map_smul,map_mul,turn_scale hr,P.involutive] at he
  simpa only [P.reflect_root,mul_neg,neg_mul] using he

theorem reverse (hr : Block.Reflects (axis M H hn) P u)
    {x y : G} (k : M.compact) {t : Coord R.rank}
    (he : (u:G) * x = y * H.radial M t * k) :
    op M (involution M x * x⁻¹) =
      turn M u (op M (involution M y)) * H.scale (P.reflect (-(t+t))) *
      turn M u (op M y⁻¹) := by
  have ht : H.scale (P.reflect (-(t+t))) =
      turn M u (op M ((H.radial M t)⁻¹ * (H.radial M t)⁻¹)) := by
    rw [← turn_scale hr,← Lie.Basis.op_radial M H]
    have ha : H.radial M (-(t+t)) = (H.radial M t)⁻¹ * (H.radial M t)⁻¹ := by
      let A := axis M H hn
      change A.a (-(t+t)) = (A.a t)⁻¹ * (A.a t)⁻¹
      rw [A.neg,A.add,mul_inv_rev]
    rw [ha]
  rw [ht,← map_mul,← map_mul,← map_mul,← map_mul,turn_op]
  congr 1
  have hl : involution M x * x⁻¹ =
      (u:G)⁻¹ * (involution M ((u:G)*x) * ((u:G)*x)⁻¹) * u := by
    rw [map_mul,involution_compact,mul_inv_rev]
    simp only [mul_assoc,inv_mul_cancel,inv_mul_cancel_left,mul_one]
  rw [hl,he,map_mul,map_mul,involution_compact,involution_axis,
    mul_inv_rev,mul_inv_rev]
  simp only [mul_assoc,mul_inv_cancel_left]


end BMSZ.Analysis.Positive.ClassicalRoots.Native
