import CombUnipotent.Theory.GoodIntegralSliceTransition

/-! # Line bundles and smooth charts from the same quotient -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral.Directional
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open Analysis.OpenCell.Induction Analysis.OpenCell.Induction.Packing
open ContDiff Filter Topology BoundedContinuousFunction
open scoped Classical ComplexConjugate

namespace Slice

open Kernel
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D] {B : G →* (D →L[ℝ] D)}
  {S : Subgroup G} {E : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [T2Space G] [FiniteDimensional ℝ D] {T : Submodule ℝ (D →L[ℝ] D)}
  {θ : S →* ℂ}

namespace Section
variable (p : Section B S E)

variable (hb : Continuous B) (n : Model (B.comp S.subtype) T) (hθ : Continuous θ)

/-- The base, representative and inverse coordinate are independent
of the choice of normalized character. -/
def bundle : Bundle (pr S) G E where
  U := p.domain
  lift := p.lift
  z := p.z
  C := multiplier θ
  cover := p.cover
  isOpen := p.open_domain
  source _ x := ⟨x,rfl⟩
  target := p.target
  coord := p.continuousOn hb
  projection i := pr_continuous.comp (p.lift_continuous i)
  overlap i j _ hx :=
    p.regular i (p.lift_continuous j).continuousAt (p.lift_smooth j).fst.contDiffAt hx
  transition i j _ hx :=
    p.transition n hθ i (p.lift_continuous j).continuousAt (p.lift_smooth j).contDiffAt hx
  cocycle := Slice.cocycle θ

theorem cosets : Cosets (p.bundle hb n hθ) S.subtype θ :=
  ⟨quotient,Slice.normalized θ,p.lift_continuous⟩

theorem charts {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {v : X → G}
    (hv : Extension.Product {d | Direction d} v) :
    SmoothCharts (p.bundle hb n hθ) B (fun y t ↦ y * v t) := by
  have : CompleteSpace D := FiniteDimensional.completeSpace ℝ D
  have he := hv.matrix (R := B) (fun _ h ↦ line_regular hb h)
  have hs (y : G) : ContDiff ℝ ∞ (graph B ∘ (fun t ↦ y * v t)) := by
    simp only [graph,Function.comp_def,mul_inv_rev,map_mul]
    exact (contDiff_const.mul he.1).prodMk (he.2.mul contDiff_const)
  have hc (y : G) : Continuous (fun t ↦ y * v t) := continuous_const.mul hv.continuous
  exact ⟨p.lift_smooth,fun y ↦ pr_continuous.comp (hc y),hs,
    fun i y _ hx ↦ p.regular i (hc y).continuousAt (hs y).fst.contDiffAt hx,
    fun i y _ hx ↦ p.transition n hθ i (hc y).continuousAt (hs y).contDiffAt hx⟩

end Section

end Slice

end BMSZ.Theory.GoodIntegral.Directional
