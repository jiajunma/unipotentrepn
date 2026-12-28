import CombUnipotent.Theory.GoodIntegralVectorFull

/-! # Continuous actions on the graph from their point values -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open MeasureTheory Filter Topology
open scoped Classical ContDiff

namespace Directional.VectorGraph

variable {H E : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
  [PolynormableSpace ℂ E] [CompleteSpace E] [FirstCountableTopology E] [T2Space E]
  {D : Set (ℝ → H)} {S : Subgroup H} {θ : S → ℂ}
  {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : H →* A} {u : V → H}
  (hu : Extension.Product {d | Direction d} u)
  (c : Extension.MatrixFrame B u) (hc : Continuous B)
  (hd : CompactJet.Detects D)

def read (y : H) : graph E D S θ →L[ℂ] E :=
  (ContinuousMap.evalCLM ℂ y).comp
    ((ContinuousLinearMap.proj []).comp (graph E D S θ).subtypeL)

omit [T2Space H] in
theorem operator (hd : CompactJet.Detects D)
    (F : H → graph E D S θ →L[ℂ] E)
    (h : ∀ w, ∃ z : graph E D S θ, ∀ y, z.val [] y = F y w) :
    ∃ T : graph E D S θ →L[ℂ] graph E D S θ, ∀ w y, (T w).val [] y = F y w := by
  choose T ht using h
  let A : graph E D S θ →ₗ[ℂ] graph E D S θ := {
    toFun := T
    map_add' := fun x y ↦ separate _ _ fun z ↦ by
      change (T (x+y)).val [] z = (T x).val [] z + (T y).val [] z
      rw [ht,ht,ht,map_add]
    map_smul' := fun a x ↦ separate _ _ fun z ↦ by
      change (T (a • x)).val [] z = a • (T x).val [] z
      rw [ht,ht,map_smul] }
  have : PolynormableSpace ℂ (graph E D S θ) := convex
  have : IsUniformAddGroup (graph E D S θ) := uniform
  have : FirstCountableTopology (graph E D S θ) := countable hd.1
  have : CompleteSpace (graph E D S θ) := complete hd.2.1
  have := frechet_baire (graph E D S θ)
  have ha : Continuous A := by
    apply QuotientDual.continuous_of_graph
    intro x y z hx hy
    apply separate
    intro t
    have hl := ((F t).continuous.tendsto _).comp hx
    have hr := ((read t).continuous.tendsto _).comp hy
    change (T x).val [] t = _
    rw [ht]
    exact tendsto_nhds_unique hl (hr.congr' (Eventually.of_forall fun n ↦ ht (z n) t))
  exact ⟨⟨A,ha⟩,ht⟩

include hu c hc hd in
omit [T2Space H] in
theorem right :
    ∃ R : H →* (graph E D S θ →L[ℂ] graph E D S θ),
      ∀ g w y, (R g w).val [] y = w.val [] (y*g) := by
  have one (g : H) : ∃ T : graph E D S θ →L[ℂ] graph E D S θ,
      ∀ w y, (T w).val [] y = w.val [] (y*g) := by
    apply operator hd (fun y ↦ read (y*g))
    intro w
    refine full hu c hc hd (f := fun y ↦ w.val [] (y*g)) ?_ ?_
    · intro l X _ _ x hx hm
      apply regular hu c hc hd w [] l X (fun z ↦ x z * g) (hx.mul continuous_const)
      simp only [Function.comp_def,map_mul]
      exact hm.mul contDiff_const
    · intro s y
      simp only [mul_assoc]
      exact w.prop.1 s (y*g)
  choose R hR using one
  let a : H →* (graph E D S θ →L[ℂ] graph E D S θ) := {
    toFun := R
    map_one' := ContinuousLinearMap.ext fun w ↦ separate _ _ fun y ↦ by
      change (R 1 w).val [] y = w.val [] y
      rw [hR,mul_one]
    map_mul' := fun g k ↦ ContinuousLinearMap.ext fun w ↦ separate _ _ fun y ↦ by
      change (R (g*k) w).val [] y = (R g (R k w)).val [] y
      rw [hR,hR,hR,mul_assoc] }
  exact ⟨a,hR⟩

end Directional.VectorGraph

end BMSZ.Theory.GoodIntegral
