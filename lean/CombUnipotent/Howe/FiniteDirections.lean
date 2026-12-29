import CombUnipotent.Howe.CoordinateDerivative
import CombUnipotent.Howe.RealCharts
import CombUnipotent.Howe.InjectiveLength
import CombUnipotent.Analysis.OpenCellCompactOneParamDerivative
import CombUnipotent.Analysis.NativeAscending

/-!
# Compact finite vectors are stable under differentiation

For the actual real covers, the derivatives in a finite matrix
chart span the derivative of every continuous one-parameter group.
After conjugation this controls the entire compact orbit of a
derivative using a fixed finite family of operators.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.QuotientDual Analysis.SectionTen Analysis.SectionTen.Moment
open Analysis.OpenCell.Compact Analysis.StarExact.Decay
open Analysis.SectionTen.InductionStep Analysis.SectionTen.InductionStep.ClassicalGroup
open scoped Matrix.Norms.Operator

variable {G B E K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] [SeparatingDual ℂ E] [Group K]
  {π : G →* (E →L[ℂ] E)} {n : ℕ} (c : Coordinates G B n)
  (hs : ∀ x, Continuous fun g ↦ π g x) {D : Fin n → E →L[ℂ] E}
  (h : ∀ j, Generates π (c.d j) (D j))

include hs h

theorem conjugate_direction {p : ℝ → G} (hp : Direction p)
    (T : Module.End ℂ E) (ht : ∀ x (L : E →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ L (π (p t) x)) (L (T x)) 0)
    (g : G) : ∃ v : Box n, ∀ x, π g (T x) = derived D v (π g x) := by
  let γ := fun t ↦ g * p t * g⁻¹
  have hc : Continuous γ := (continuous_const.mul hp.cont).mul continuous_const
  have hz : γ 0 = 1 := by simp [γ,hp.zero]
  have := FiniteDimensional.completeSpace ℝ B
  have hd := OneParam.differentiable (c.T ∘ γ) (c.cont.comp hc)
    (by rw [Function.comp_apply,hz,map_one]) (by
      intro s t
      simp only [Function.comp_apply,← map_mul]
      simp [γ,hp.add,mul_assoc])
  refine ⟨c.P (deriv (c.T ∘ γ) 0),fun x ↦ ?_⟩
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  have he := coordinate_derivative c hs h (π g x) L hc.continuousAt hz (hd 0).hasDerivAt
  have hf : (fun t ↦ L (π (γ t) (π g x))) =
      fun t ↦ (L.comp (π g)) (π (p t) x) := by
    funext t
    simp only [← mul_apply_eq_comp,← map_mul,ContinuousLinearMap.comp_apply]
    simp [γ,mul_assoc,map_mul,mul_apply_eq_comp]
  rw [hf] at he
  exact (ht x (L.comp (π g))).unique he

theorem finite_direction {p : ℝ → G} (hp : Direction p)
    (T : Module.End ℂ E) (ht : ∀ x (L : E →L[ℂ] ℂ),
      HasDerivAt (fun t ↦ L (π (p t) x)) (L (T x)) 0)
    {i : K →* G} {x : E} (hx : FiniteOrbit i π x) : FiniteOrbit i π (T x) := by
  let V := Submodule.span ℂ (Set.range fun k ↦ π (i k) x)
  let W := ⨆ j, V.map (D j).toLinearMap
  have hv : FiniteDimensional ℂ V := hx
  have hw : FiniteDimensional ℂ W := Module.Finite.iff_fg.mpr <|
    Submodule.fg_iSup (fun j ↦ V.map (D j).toLinearMap)
      (fun j ↦ (Module.Finite.iff_fg.mp hv).map _)
  apply Submodule.finiteDimensional_of_le (S₂ := W)
  apply Submodule.span_le.mpr
  rintro _ ⟨k,rfl⟩
  obtain ⟨v,hv⟩ := conjugate_direction c hs h hp T ht (i k)
  change π (i k) (T x) ∈ W
  rw [hv x]
  simp only [derived,sum_apply]
  refine W.sum_mem fun j _ ↦ W.smul_mem (v j : ℂ) ?_
  exact (le_iSup (fun j ↦ V.map (D j).toLinearMap) j)
    (show D j (π (i k) x) ∈ V.map (D j).toLinearMap from
      ⟨_,Submodule.subset_span (Set.mem_range_self k),rfl⟩)

end BMSZ.Howe.Scale

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open BMSZ.Analysis.SectionTen.Moment HarishChandra StarExact.Decay OpenCell.Compact BMSZ.Howe.Scale
open scoped Matrix.Norms.Operator

variable {A : ClassicalGroup} {E : Type} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] {π : A.G →* (E →L[ℂ] E)}

theorem SmoothModerate.finite_stable (a : SmoothModerate A π) (d : A.CoverData)
    (B : Differential (A.native.paths d.finite) π) :
    HarishChandra.Stable (π := π) A.native.K.subtype B (finiteSpace A.native.K.subtype π) := by
  have := a.poly
  have := a.separated
  have := Moment.separating (X := E)
  obtain ⟨D,hD⟩ := (coordinates d).axes.generators a
  refine ⟨le_rfl,HarishChandra.compact_stable,fun j x hx ↦ ?_⟩
  have p : Direction ((A.native.paths d.finite).line j) :=
    let h := (A.native.axes d.finite).axis j
    ⟨h.cont,h.zero,h.add⟩
  exact finite_direction (coordinates d) a.strong (D := D) hD p (B.atLine j) (B.deriv j) hx

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
