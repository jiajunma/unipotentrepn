import CombUnipotent.Analysis.OpenCellCompactWalSymmetries

/-! # Projection onto simultaneous symmetry and commutation conditions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory Filter Topology
open scoped Classical InnerProductSpace Matrix

namespace Compact.Siegel
namespace Radical
open ContinuousLinearMap
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
local notation "Mat" => (D →L[ℝ] D)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def average (a b c : Module.End ℝ E) :=
  (1/8:ℝ) • ((1+a)*(1+b)*(1+c))

theorem stays (a b c : Module.End ℝ E) (ha : a*a=1) : a * average a b c = average a b c := by
  rw [average,mul_smul_comm,← mul_assoc,← mul_assoc,mul_add a 1 a,ha,mul_one,add_comm a]

theorem average_swap {a b c : Module.End ℝ E} (h : a*b=b*a) :
    average a b c = average b a c := by
  rw [average,average]
  have he : (1+a)*(1+b) = (1+b)*(1+a) := by
    simp only [add_mul,one_mul,mul_add,mul_one,h]
    abel
  rw [he]

theorem average_swap' {a b c : Module.End ℝ E} (h : b*c=c*b) :
    average a b c = average a c b := by
  rw [average,average,mul_assoc,mul_assoc]
  have he : (1+b)*(1+c) = (1+c)*(1+b) := by
    simp only [add_mul,one_mul,mul_add,mul_one,h]
    abel
  rw [he]

theorem proj {a b c : Module.End ℝ E} (ha : a*a=1) (hb : b*b=1) (hc : c*c=1)
    (hab : a*b=b*a) (hac : a*c=c*a) (hbc : b*c=c*b) (S : Submodule ℝ E)
    (hS : ∀ X, X ∈ S ↔ a X = X ∧ b X = X ∧ c X = X) :
    LinearMap.IsProj S (average a b c) := by
  refine ⟨fun X ↦ (hS _).mpr ⟨?_,?_,?_⟩,fun X hX ↦ ?_⟩
  · exact DFunLike.congr_fun (stays a b c ha) X
  · rw [average_swap hab]
    exact DFunLike.congr_fun (stays b a c hb) X
  · rw [average_swap' hbc,average_swap hac]
    exact DFunLike.congr_fun (stays c a b hc) X
  · obtain ⟨h₁,h₂,h₃⟩ := (hS X).mp hX
    simp only [average,LinearMap.smul_apply,mul_apply_eq_comp,LinearMap.add_apply,
      one_apply_eq_self,h₁,h₂,h₃,map_add]
    module

end Radical
end Compact.Siegel
end BMSZ.Analysis.OpenCell
