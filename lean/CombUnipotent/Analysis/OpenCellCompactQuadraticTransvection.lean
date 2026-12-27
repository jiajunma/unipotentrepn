import CombUnipotent.Analysis.OpenCellCompactQuadraticCover

/-! # Real symplectic transvections and paths -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace Symplectic
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (F : W →ₗ[ℝ] W →ₗ[ℝ] ℝ)
  (ha : ∀ x, F x x = 0) (hn : ∀ x, (∀ y, F x y = 0) → x = 0)

def matrices := {A : W →L[ℝ] W | ∀ x y, F (A x) (A y) = F x y}

omit [FiniteDimensional ℝ W] in
theorem one_mem : (1:(W →L[ℝ] W)) ∈ matrices F := fun _ _ ↦ rfl

def transvection (v : W) (c : ℝ) : W →L[ℝ] W :=
  1 + c • (ContinuousLinearMap.toSpanSingleton ℝ v).comp (F v).toContinuousLinearMap

theorem transvection_apply (v : W) (c : ℝ) (x : W) :
    transvection F v c x = x + c • (F v x • v) := rfl

omit [FiniteDimensional ℝ W] in
include ha in
theorem skew (x y : W) : F x y = - F y x := by
  have h := ha (x+y)
  simp only [map_add,LinearMap.add_apply,ha,zero_add,add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

include ha in
theorem transvection_mem (v : W) (c : ℝ) : transvection F v c ∈ matrices F := by
  intro x y
  simp only [transvection_apply,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,ha,skew F ha x v]
  ring

include ha in
theorem step_mem {A : W →L[ℝ] W} (h : A ∈ matrices F) (v : W) (c : ℝ) :
    transvection F v c * A ∈ matrices F :=
  fun x y ↦ (transvection_mem F ha v c (A x) (A y)).trans (h x y)

include ha in
theorem step_joined {A : W →L[ℝ] W} (h : A ∈ matrices F) (v : W) (c : ℝ) :
    JoinedIn (matrices F) A (transvection F v c * A) := by
  let f := fun t ↦ transvection F v t * A
  have hf : Continuous f := by unfold f transvection; fun_prop
  have h0 : f 0 = A := by simp [f,transvection]
  have hp := isPathConnected_univ.image hf
  have hr := hp.joinedIn A ⟨0,trivial,h0⟩ (f c) ⟨c,trivial,rfl⟩
  exact hr.mono (by rintro _ ⟨t,_,rfl⟩; exact step_mem F ha h v t)

def fixed (A : W →L[ℝ] W) := LinearMap.eqLocus A.toLinearMap LinearMap.id
end Symplectic
end Compact
end BMSZ.Analysis.OpenCell
