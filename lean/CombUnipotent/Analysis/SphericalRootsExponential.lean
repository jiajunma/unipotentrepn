import CombUnipotent.Analysis.SphericalRootsRead

/-! # The two factors in the Gram product of a rank-one unipotent -/

noncomputable section
namespace BMSZ.Analysis.Positive.ClassicalRoots.Native
open RootDensity ClassicalSpace Real Polar Polar.Lie
open scoped Matrix.Norms.Operator

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {H : Seed C R}
  {X Y Z : Module.End ℂ V} {χ ψ : Coord R.rank → ℝ}
  {G : Type*} [Group G] [TopologicalSpace G] {M : C.MatrixModel G}
  (h : Matched C R) (P : Simple R)

omit [FiniteDimensional ℂ V] in
theorem theta_one (C : ClassicalSpace V) : C.theta 1 = 1 := by
  ext x
  obtain ⟨y,rfl⟩ := Conjugacy.L_surj C x
  rw [C.theta_L]
  rfl

omit [FiniteDimensional ℂ V] in
theorem theta_quad (C : ClassicalSpace V) (X Z : Module.End ℂ V) :
    C.theta (quad X Z) = quad (C.theta X) (C.theta Z) := by
  rw [quad,quad,map_add,map_add,map_add,theta_one,map_smul,C.theta_mul]

theorem theta_ex (C : ClassicalSpace V) (X : Module.End ℂ V) :
    C.theta (ex (matrices C) X) = ex (matrices C) (C.theta X) := by
  refine Lie.compare (matrices C) (C.theta.restrictScalars ℝ) LinearMap.id X (C.theta X) ?_
  intro n
  change C.theta (X ^ n) = C.theta X ^ n
  induction n with
  | zero => rw [pow_zero,pow_zero,theta_one]
  | succ n ih => rw [pow_succ,pow_succ,C.theta_mul,ih]

variable [IsTopologicalGroup G] (hn : M.Native)

def unip (x : Block.X P) := (place P).u (nativeGerm h hn) x

def horiz (x : Block.X P) := C.theta (root h P (x.1,0))
def vert (x : Block.X P) := C.theta (root h P (0,x.2))

theorem unip_op (x : Block.X P) : op M (unip h P hn x) =
    ex (matrices C) (root h P x) := by
  apply (matrices C).injective
  change mat M (exponential M (basis h) (positive _ (order R) ((place P).e x))) = _
  rw [exp_matrix,ex_map]
  rfl

theorem unip_theta (x : Block.X P) : op M (involution M (unip h P hn x)) =
    quad (horiz h P x) (vert h P x) := by
  rw [involution_op,unip_op,theta_ex,root_add,map_add]
  exact quad_exp (horizontal h P x.1) (vertical h P x.2)

theorem unip_inv (x : Block.X P) : op M (unip h P hn x)⁻¹ =
    quad (-C.theta (horiz h P x)) (-C.theta (vert h P x)) := by
  have he : op M (unip h P hn x)⁻¹ = ex (matrices C) (-root h P x) := by
    rw [← mul_one (op M _),← ex_inv (matrices C) (root h P x),
      ← unip_op h P hn,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  rw [he,← C.theta_sq (ex _ _),theta_ex,map_neg,root_add,map_add,neg_add,
    quad_exp (horizontal h P x.1).opp (vertical h P x.2).opp,theta_quad,map_neg,map_neg]
  rfl

theorem unip_gram (x : Block.X P) :
    op M (involution M (unip h P hn x) * (unip h P hn x)⁻¹) =
      gram C (horiz h P x) (vert h P x) := by rw [map_mul,unip_theta,unip_inv,gram]


end BMSZ.Analysis.Positive.ClassicalRoots.Native
