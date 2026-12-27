import CombUnipotent.Theory.GoodDifferentialApplication
import CombUnipotent.Analysis.IntegralCycleFamilyDualDirections
import CombUnipotent.Analysis.IntegralFockDoubleFinite
import CombUnipotent.Analysis.IntegralFockNative
import CombUnipotent.Analysis.OpenCellCompactOneParamAll

/-! # The real tangent of a one-parameter subgroup of the defining group -/

noncomputable section

namespace BMSZ.Theory.GoodDirections
open Analysis (Kind)
open DualPart Orbit Counting Counting.BlockSigns
open Construction
open Analysis.SectionTen.InductionStep Analysis.Positive Analysis.Symplectic
open scoped Classical ComplexConjugate
open Analysis.SectionTen Analysis.SectionTen.Moment
open GoodTower GoodCoinvariant GoodParameter
open Analysis.SectionTen.Moment.Cycle.Stabilizer FamilyBounds
open Analysis.Heisenberg
open Analysis (CompletedTensor Model pureTensor)
open scoped ContDiff
open _root_.ACResult _root_.ILS Orbit.MYD
open Analysis.OpenCell.Compact
open GoodDifferential
open Analysis.Polar.Lie NormedSpace
open scoped Matrix.Norms.Operator

variable {S : ClassicalGroup} {d : ℝ → S.G} {X : Mat S.V}

theorem tangent (h : Direction d)
    (hx : HasDerivAt (S.native.represent ∘ d) X 0) :
    ∃ A : real S.space, matrices S.space A.val = X := by
  let U := (real S.space).map (matrices S.space).toLinearMap
  let f := S.native.represent ∘ d
  have hi (t : ℝ) : d (-t) = (d t)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← h.add,neg_add_cancel,h.zero])
  have hm (t : ℝ) : f t - f (-t) ∈ U := by
    refine ⟨_,difference S.matrix (S.native.cover.proj (d t)),?_⟩
    change matrices S.space (op S.matrix _ - op S.matrix _) = f t - f (-t)
    rw [map_sub,← map_inv]
    simp only [f,Function.comp_apply,hi]
    rfl
  have hy : HasDerivAt f X (-(0:ℝ)) := by rw [neg_zero]; exact hx
  have hz := hy.scomp (h := fun t ↦ -t) 0 (hasDerivAt_id' (0:ℝ)).neg
  have he : HasDerivAt (fun t ↦ f t - f (-t)) ((2:ℝ) • X) 0 := by
    simpa only [neg_one_smul,sub_neg_eq_add,two_smul] using! hx.sub hz
  have hu : (2:ℝ) • X ∈ U := by
    apply U.isClosed_of_finiteDimensional.mem_of_tendsto he.tendsto_slope_zero
    exact Filter.Eventually.of_forall fun t ↦ U.smul_mem _ (U.sub_mem (hm _) (hm _))
  have hv : X ∈ U := (U.smul_mem_iff (by norm_num : (2:ℝ) ≠ 0)).mp hu
  obtain ⟨A,ha,e⟩ := hv
  exact ⟨⟨A,ha⟩,e⟩

theorem exp_derivative (X : Mat S.V) :
    HasDerivAt (fun t : ℝ ↦ exp (t • X)) X 0 := by
  simpa only [zero_smul,NormedSpace.exp_zero,one_mul] using! hasDerivAt_exp_smul_const X (0:ℝ)

theorem exponential (h : Direction d) :
    ∃ A : real S.space, ∀ t : ℝ, S.native.represent (d t) = exp (t • matrices S.space A.val) := by
  have hc : Continuous S.native.represent :=
    (mat_cont S.matrix S.native.native).comp S.native.cover.cont
  obtain ⟨X,hx⟩ := OneParam.exponential (S.native.represent ∘ d) (hc.comp h.cont)
    (by rw [Function.comp_apply,h.zero,map_one]) (by
      intro a b
      simp only [Function.comp_apply,h.add,map_mul])
  have hd : HasDerivAt (S.native.represent ∘ d) X 0 := by
    rw [funext hx]
    exact exp_derivative (S := S) X
  obtain ⟨A,rfl⟩ := tangent h hd
  exact ⟨A,hx⟩

end BMSZ.Theory.GoodDirections
