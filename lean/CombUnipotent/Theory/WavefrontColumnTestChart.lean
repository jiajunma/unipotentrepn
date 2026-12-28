import CombUnipotent.Theory.WavefrontColumnTestSpace
import CombUnipotent.Theory.GoodIntegralSourceSmooth

/-! # Inversion and compact parameter words on a matrix chart -/

noncomputable section
namespace BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
open Analysis Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open GoodIntegral.Directional GoodIntegral.Directional.Schwartz
open Filter Topology MeasureTheory BoundedContinuousFunction
open scoped Classical ContDiff

variable {G V A : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {B : G →* A} {u : V → G} {f : G → ℂ}
  (hu : Extension.Product {d | Direction d} u)
  (c : Extension.MatrixFrame B u) (hc : Continuous B)

include hu c hc in
theorem jets_iff_ordinary :
    Jets f ↔ ∀ y, ContDiff ℝ ∞ (fun x ↦ f (y * u x)) := by
  have e := Extension.smooth_eq_ordinary hu c hc (fun _ h ↦ h)
    (fun _ h ↦ line_regular hc h)
  constructor
  · intro hf
    let g : C(G,ℂ) := ⟨f,hf.continuous⟩
    have hg : g ∈ Extension.smooth {d | Direction d} := hf
    rw [e] at hg
    exact hg
  intro hf
  obtain ⟨v,_,hv,he⟩ := c.retract hc hu.continuous hu.zero (word_regular hc hu)
  let g : C(G,ℂ) := ⟨f,Extension.ordinary_continuous hv he hf hc⟩
  have hg : g ∈ Extension.ordinary u := hf
  rw [← e] at hg
  exact hg

include hu in
omit [IsTopologicalGroup G] [CompleteSpace V] in
theorem chart_word (P : Type) [TopologicalSpace P] (g : G) :
    Schwartz.Word (fun z ↦ fun _ : P ↦ g * u z) := by
  apply (Schwartz.Word.compact (fun _ ↦ g) continuous_const).mul
  induction hu with
  | unit => exact .compact _ continuous_const
  | step _ hd _ l ih => exact ih.mul (.line _ hd l)

include hu c hc in
theorem Jets.inverse (hf : Jets f) : Jets fun g ↦ f g⁻¹ := by
  apply (jets_iff_ordinary hu c hc).mpr
  intro g
  exact (parameter hu c hc ((jets_iff_ordinary hu c hc).mp hf)
    (inverse_word (chart_word hu Unit g))).point ()

end BMSZ.Theory.WavefrontRow.Incidence.Germs.Column
