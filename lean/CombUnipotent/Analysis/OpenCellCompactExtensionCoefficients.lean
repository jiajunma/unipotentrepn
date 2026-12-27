import CombUnipotent.Analysis.OpenCellCompactExtensionAverage

/-! # Polynomial dependence of all transported infinitesimal generators -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension
variable {H E W : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup W] [Module ℝ W] {a v : Set (H → ℂ)} {u v' : H → E}

def Algebraic (a : Set (H → ℂ)) (u : H → E) : Prop :=
  ∀ L : E →ₗ[ℝ] ℂ, Poly a (fun h ↦ L (u h))

namespace Algebraic

theorem const (a : Set (H → ℂ)) (x : E) : Algebraic a (fun _ ↦ x) :=
  fun _ ↦ Poly.const _

theorem map (hu : Algebraic a u) (T : E →ₗ[ℝ] W) :
    Algebraic a (fun h ↦ T (u h)) := fun L ↦ hu (L.comp T)

theorem neg (hu : Algebraic a u) : Algebraic a (fun h ↦ -u h) :=
  hu.map (-LinearMap.id)

theorem pair {w : H → W} (hu : Algebraic a u) (hw : Algebraic a w) :
    Algebraic a (fun h ↦ (u h,w h)) := by
  intro L
  have e (h) : L (u h,w h) =
      (L.comp (LinearMap.inl ℝ E W)) (u h) + (L.comp (LinearMap.inr ℝ E W)) (w h) := by
    simp only [LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,← map_add]
    simp
  simp_rw [e]
  exact (hu _).add (hw _)

variable [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem coord (hu : Algebraic a u) (L : E →ₗ[ℝ] ℝ) :
    Poly a (fun h ↦ (L (u h) : ℂ)) := hu (Complex.ofRealCLM.toLinearMap.comp L)

theorem apply (hu : Algebraic a u) (L : H → E →ₗ[ℝ] ℂ)
    (h : ∀ x, Jet a v (fun y ↦ L y x)) : Jet a v (fun y ↦ L y (u y)) := by
  let b := Module.Free.chooseBasis ℝ E
  have he (y) : L y (u y) = ∑ i, (b.coord i (u y) : ℂ) * L y (b i) := by
    conv_lhs => rw [← b.sum_repr (u y)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul,Complex.real_smul]; rfl
  simp_rw [he]
  exact Jet.sum _ (F := fun i y ↦ (b.coord i (u y) : ℂ) * L y (b i))
    (fun i ↦ (h _).mul (hu.coord _))

theorem bilinear (hu : Algebraic a u) (hv : Algebraic a v')
    (T : E →ₗ[ℝ] E →ₗ[ℝ] W) : Algebraic a (fun h ↦ T (u h) (v' h)) := by
  intro L
  let b := Module.Free.chooseBasis ℝ E
  have he (y) : L (T (u y) (v' y)) = ∑ i, (b.coord i (u y) : ℂ) * L (T (b i) (v' y)) := by
    conv_lhs => rw [← b.sum_repr (u y)]
    rw [map_sum,LinearMap.sum_apply,map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul,LinearMap.smul_apply,map_smul,Complex.real_smul]; rfl
  simp_rw [he]
  exact Poly.sum _ (F := fun i y ↦ (b.coord i (u y) : ℂ) * L (T (b i) (v' y)))
    (fun i ↦ (hu.coord _).mul (hv (L.comp (T _))))

theorem mul {R : Type*} [Ring R] [Algebra ℝ R] [FiniteDimensional ℝ R] {f g : H → R}
    (hf : Algebraic a f) (hg : Algebraic a g) : Algebraic a (fun h ↦ f h * g h) :=
  hf.bilinear hg (LinearMap.mul ℝ R)

end Algebraic
end Extension
end Compact
end BMSZ.Analysis.OpenCell
