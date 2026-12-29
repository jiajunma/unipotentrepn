import CombUnipotent.Howe.TraceWords

/-!
# Equivariance of the ordered traces

The induction keeps a variable matrix in the trace and transfers
conjugation one letter at a time across the trace-dual bases.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.Polar.Lie Analysis.RootDensity ClassicalSpace
open LinearMap Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {R : Signature} {ι : Type} [Fintype ι]

variable {G : Type} [Group G] [TopologicalSpace G]
  (M : C.MatrixModel G) (g : G)

def conjEnd (Z : Module.End ℂ V) : Module.End ℂ V :=
  op M g * Z * op M g⁻¹

omit [FiniteDimensional ℂ V] in
theorem conjEnd_one : conjEnd M g 1 = 1 := by
  rw [conjEnd,mul_one,← map_mul,mul_inv_cancel,map_one]

omit [FiniteDimensional ℂ V] in
theorem conjEnd_mul (Z : Module.End ℂ V) (Y : real C) :
    conjEnd M g (Z * (adjointOp M g⁻¹ Y).val) = conjEnd M g Z * Y.val := by
  simp only [conjEnd,adjointOp,inv_inv,mul_assoc]
  rw [← map_mul,mul_inv_cancel,map_one,mul_one]

variable (R) (a : Module.Basis ι ℝ (real C)) {E : Type} [AddCommGroup E] [Module ℂ E]
  (D : real C →ₗ[ℝ] Module.End ℂ E) (u : Module.End ℂ E)

def traces (m : ℕ) : Module.End ℂ V →ₗ[ℂ] Module.End ℂ E :=
  orderedTrace (fun i ↦ (dualAxis R a i).val) (fun i ↦ D (a i)) m

theorem traces_zero (Z : Module.End ℂ V) :
    traces R a D 0 Z = trace ℂ V Z • (1 : Module.End ℂ E) :=
  traceWords_zero _ _ _

theorem traces_succ (m : ℕ) (Z : Module.End ℂ V) :
    traces R a D (m+1) Z = ∑ i, D (a i) * traces R a D m (Z * (dualAxis R a i).val) :=
  traceWords_succ _ _ _ _

theorem traces_conjugate (hu : ∀ X, D (adjointOp M g X) * u = u * D X)
    (m : ℕ) (Z : Module.End ℂ V) :
    traces R a D m (conjEnd M g Z) * u = u * traces R a D m Z := by
  induction m generalizing Z with
  | zero =>
    have ht : trace ℂ V (conjEnd M g Z) = trace ℂ V Z := by
      rw [conjEnd,trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
    rw [traces_zero,traces_zero,ht,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  | succ m ih =>
    let F : real C →ₗ[ℝ] real C →ₗ[ℝ] Module.End ℂ E :=
      LinearMap.mk₂ ℝ (fun X Y : real C ↦ D X * u * traces R a D m (Z * Y.val))
        (fun X Y W ↦ by rw [map_add,add_mul,add_mul])
        (fun t X W ↦ by rw [map_smul,smul_mul_assoc,smul_mul_assoc])
        (fun X Y W ↦ by rw [Submodule.coe_add,mul_add,map_add,mul_add])
        (fun t X W ↦ by
          rw [Submodule.coe_smul_of_tower,mul_smul_comm,LinearMap.map_smul_of_tower,
            mul_smul_comm])
    have eq := basis_transfer a M g R F
    change (∑ i, D (adjointOp M g (a i)) * u * traces R a D m (Z * (dualAxis R a i).val)) =
      ∑ i, D (a i) * u * traces R a D m (Z * (adjointOp M g⁻¹ (dualAxis R a i)).val) at eq
    rw [traces_succ,traces_succ,sum_mul,mul_sum]
    simp only [hu,mul_assoc] at eq
    refine Eq.trans ?_ eq.symm
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,← ih,conjEnd_mul]

theorem traces_commute (hu : ∀ X, D (adjointOp M g X) * u = u * D X) (m : ℕ) :
    Commute (traces R a D m 1) u := by
  have e := traces_conjugate R M g a D u hu m 1
  rw [conjEnd_one] at e
  exact e

theorem traces_continuous [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (h : ∀ X, Continuous (D X)) (m : ℕ) (Z : Module.End ℂ V) :
    Continuous (traces R a D m Z) := by
  induction m generalizing Z with
  | zero =>
    rw [traces_zero]
    exact continuous_const.smul continuous_id
  | succ m ih =>
    let F := fun i ↦ D (a i) * traces R a D m (Z * (dualAxis R a i).val)
    rw [traces_succ]
    change Continuous (fun x ↦ (∑ i, F i) x)
    simp only [LinearMap.sum_apply]
    exact continuous_finsetSum _ fun i _ ↦ (h (a i)).comp (ih (Z * (dualAxis R a i).val))

end BMSZ.Howe.Scale
