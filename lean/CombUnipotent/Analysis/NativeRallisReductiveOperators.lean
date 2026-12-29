import CombUnipotent.Analysis.NativeRallisReductiveAdjoint

/-! # Ordered invariant trace operators -/

noncomputable section
namespace BMSZ.Analysis.OpenCell.Reductive
open BMSZ.Howe.Scale LinearMap Finset
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {n : ℕ}
  {G R : Type} [Group G] [TopologicalSpace G] [NormedRing R] [NormedAlgebra ℝ R]
  {c : Frame V n} (M : Model G R c) (g : G)

def conjEnd (Z : Module.End ℂ V) : Module.End ℂ V :=
  M.op g * Z * M.op g⁻¹

theorem conjEnd_one : conjEnd M g 1 = 1 := by
  rw [conjEnd,mul_one,← map_mul,mul_inv_cancel,map_one]

theorem conjEnd_mul (Z : Module.End ℂ V) (Y : c.lie) :
    conjEnd M g (Z * (M.realAd g⁻¹ Y).val) = conjEnd M g Z * Y.val := by
  simp only [conjEnd,Model.realAd_apply,inv_inv,mul_assoc]
  rw [← map_mul,mul_inv_cancel,map_one,mul_one]

variable {E : Type} [AddCommGroup E] [Module ℂ E]
  (D : c.lie →ₗ[ℝ] Module.End ℂ E) (u : Module.End ℂ E)

def traces (c : Frame V n) (D : c.lie →ₗ[ℝ] Module.End ℂ E) (m : ℕ) : Module.End ℂ V →ₗ[ℂ] Module.End ℂ E :=
  orderedTrace (fun i ↦ (c.axisDual i).val) (fun i ↦ D (c.a i)) m

theorem traces_zero (Z : Module.End ℂ V) :
    traces c D 0 Z = trace ℂ V Z • (1 : Module.End ℂ E) :=
  traceWords_zero _ _ _

theorem traces_succ (m : ℕ) (Z : Module.End ℂ V) :
    traces c D (m+1) Z = ∑ i, D (c.a i) * traces c D m (Z * (c.axisDual i).val) :=
  traceWords_succ _ _ _ _

theorem traces_conjugate (hu : ∀ X, D (M.realAd g X) * u = u * D X)
    (m : ℕ) (Z : Module.End ℂ V) :
    traces c D m (conjEnd M g Z) * u = u * traces c D m Z := by
  induction m generalizing Z with
  | zero =>
    have ht : trace ℂ V (conjEnd M g Z) = trace ℂ V Z := by
      rw [conjEnd,trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
    rw [traces_zero,traces_zero,ht,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  | succ m ih =>
    let F : c.lie →ₗ[ℝ] c.lie →ₗ[ℝ] Module.End ℂ E :=
      LinearMap.mk₂ ℝ (fun X Y : c.lie ↦ D X * u * traces c D m (Z * Y.val))
        (fun X Y W ↦ by rw [map_add,add_mul,add_mul])
        (fun t X W ↦ by rw [map_smul,smul_mul_assoc,smul_mul_assoc])
        (fun X Y W ↦ by rw [Submodule.coe_add,mul_add,map_add,mul_add])
        (fun t X W ↦ by
          rw [Submodule.coe_smul_of_tower,mul_smul_comm,LinearMap.map_smul_of_tower,
            mul_smul_comm])
    have eq := M.basis_transfer g F
    change (∑ i, D (M.realAd g (c.a i)) * u * traces c D m (Z * (c.axisDual i).val)) =
      ∑ i, D (c.a i) * u * traces c D m (Z * (M.realAd g⁻¹ (c.axisDual i)).val) at eq
    rw [traces_succ,traces_succ,sum_mul,mul_sum]
    simp only [hu,mul_assoc] at eq
    refine Eq.trans ?_ eq.symm
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,← ih,conjEnd_mul]

theorem traces_commute (hu : ∀ X, D (M.realAd g X) * u = u * D X) (m : ℕ) :
    Commute (traces c D m 1) u := by
  have e := traces_conjugate M g D u hu m 1
  rw [conjEnd_one] at e
  exact e

theorem traces_continuous [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (h : ∀ X, Continuous (D X)) (m : ℕ) (Z : Module.End ℂ V) :
    Continuous (traces c D m Z) := by
  induction m generalizing Z with
  | zero =>
    rw [traces_zero]
    exact continuous_const.smul continuous_id
  | succ m ih =>
    let F := fun i ↦ D (c.a i) * traces c D m (Z * (c.axisDual i).val)
    rw [traces_succ]
    change Continuous (fun x ↦ (∑ i, F i) x)
    simp only [LinearMap.sum_apply]
    exact continuous_finsetSum _ fun i _ ↦ (h (c.a i)).comp (ih (Z * (c.axisDual i).val))

end BMSZ.Analysis.OpenCell.Reductive
