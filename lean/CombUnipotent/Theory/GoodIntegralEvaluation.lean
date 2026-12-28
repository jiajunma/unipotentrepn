import CombUnipotent.Theory.GoodIntegralCurve

/-! # Only scalar values of derivatives of sections along the group are needed -/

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

variable {I G : Type*} [Group G] [TopologicalSpace G]
  {ρ : G →* (E →L[ℂ] E)} {e : I → E →L[ℂ] ℂ}

/-- A pointwise derivative test for a strongly continuous representation
on a space of scalar functions with translation-invariant evaluations. -/
structure Evaluation (e : I → E →L[ℂ] ℂ) (ρ : G →* (E →L[ℂ] E)) : Prop where
  separates : ∀ x y, (∀ i, e i x = e i y) → x = y
  moves : ∀ i g, ∃ j, ∀ x, e i (ρ g x) = e j x
  lines : ∀ d : ℝ → G, Direction d → ∀ x, Continuous (fun t ↦ ρ (d t) x)
  pointwise : ∀ d : ℝ → G, Direction d → ∀ x, ∃ y,
    ∀ i, HasDerivAt (fun s ↦ e i (ρ (d s) x)) (e i y) 0

theorem Evaluation.first (h : Evaluation e ρ) : InfinitesimalAction ρ := by
  intro d hd x
  obtain ⟨y,hy⟩ := h.pointwise _ hd x
  have he (i t) :
      HasDerivAt (fun s ↦ e i (ρ (d s) x)) (e i (ρ (d t) y)) t := by
    obtain ⟨j,hj⟩ := h.moves i (d t)
    have a : HasDerivAt (fun s ↦ e i (ρ (d (t+s)) x)) (e i (ρ (d t) y)) 0 := by
      have eq (s) : ρ (d (t+s)) x = ρ (d t) (ρ (d s) x) := by
        rw [hd.add,map_mul]
        rfl
      simp only [eq,hj]
      exact hy j
    rw [← sub_self t] at a
    simpa only [add_sub_cancel] using a.comp_sub_const t t
  refine ⟨y,fun L ↦ ?_⟩
  have hl := curve e h.separates (f := fun s ↦ ρ (d s) x) (h.lines _ hd y) he L 0
  rw [hd.zero,map_one] at hl
  exact hl

theorem translate {e : G → E →L[ℂ] ℂ} (h : Evaluation e ρ)
    (hs : ∀ g a x, e a (ρ g x) = e (g⁻¹*a) x) : Translations e := by
  intro d hd x
  obtain ⟨y,hy⟩ := h.first d hd x
  exact ⟨y,fun t ↦ ρ (d t) x,hy,Eventually.of_forall fun _ a ↦ hs _ a x⟩

end Directional

end BMSZ.Theory.GoodIntegral
