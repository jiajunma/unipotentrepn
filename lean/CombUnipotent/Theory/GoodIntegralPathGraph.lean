import CombUnipotent.Theory.GoodIntegralPathTests

/-! # The closed graph argument for averages in a Fréchet section space -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

open Frechet

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]

private theorem graph_source {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] (T : X →ₗ[ℂ] E)
    (h : ∀ x y (z : ℕ → X), Tendsto z atTop (𝓝 x) →
      Tendsto (fun n ↦ T (z n)) atTop (𝓝 y) → T x = y) :
    Continuous T :=
  Analysis.QuotientDual.continuous_of_graph T h

/-- A realization for every functional on the time interval is
automatically continuous in the dual norm as a map into the Fréchet space. -/
theorem lift_tests {I : Type*} (e : I → E →L[ℂ] ℂ) (v : I → C(↥Segment,ℂ))
    (hi : ∀ x y, (∀ i, e i x = e i y) → x = y)
    (h : ∀ H : Test, ∃ x, ∀ i, e i x = H (v i)) :
    ∃ T : Test →L[ℂ] E, ∀ H i, e i (T H) = H (v i) := by
  choose f hf using h
  let T : Test →ₗ[ℂ] E :=
    { toFun := f
      map_add' a b := hi _ _ fun i ↦ by rw [hf,map_add,hf,hf]; rfl
      map_smul' c a := hi _ _ fun i ↦ by rw [hf,map_smul,hf]; rfl }
  have hc : Continuous T := by
    refine graph_source (X := Test) T ?_
    intro x y z hx hy
    apply hi
    intro i
    have hv : Tendsto (fun n ↦ z n (v i)) atTop (𝓝 (x (v i))) :=
      ((show Continuous (fun H : Test ↦ H (v i)) by fun_prop).tendsto x).comp hx
    have he := ((e i).continuous.tendsto _).comp hy
    rw [show e i (T x) = x (v i) from hf _ _]
    exact tendsto_nhds_unique hv (he.congr' (Eventually.of_forall fun n ↦ hf (z n) i))
  exact ⟨⟨T,hc⟩,hf⟩

end Directional

end BMSZ.Theory.GoodIntegral
