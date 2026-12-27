import CombUnipotent.Analysis.OpenCellCompactTenArc

/-! # Movement of a quaternionic line modulo an already fixed subspace -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped ComplexConjugate
namespace Siegel
namespace Quaternionic
variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {U I : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {D : Datum I U} (E : D.Paper V) (hJ : E.s = -1)
  {P : Type*} [Group P] [TopologicalSpace P] (S : D.Parabolic P)
  {M : Type*} [CommMonoid M] (ψ : P →* M)

include hJ in
theorem scalar {x y : V} {p : Submodule ℂ V} (hx : x ∉ p) (hy : y ∉ p)
    (hp : ∀ v ∈ p, E.J v ∈ p) :
    ∃ A : D.levi, S.scalar ψ A ∧ IsUnit A.val ∧ E.complexBlock A x = y ∧
      ∀ v ∈ p, E.complexBlock A v = v := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_injective E.e.toLinearMap E.e.injective
  have : FiniteDimensional ℂ V := Module.Finite.of_restrictScalars_finite ℝ ℂ V
  obtain ⟨f,hx',hy',hf⟩ := functional hx hy
  obtain ⟨d,e,he⟩ := choose E hJ f x y hx'
  have ht : PreconnectedSpace (params f x y) := connected f x y hx'
  let g := curve E hJ f d e
  have hu (z : params f x y) : IsUnit (g z.val).val := by
    rw [← E.unit_block]
    have he' : E.complexBlock (g z.val) =
        step E.J f (z.val.re • d + z.val.im • e) :=
      LinearMap.ext (curve_apply E hJ f d e _)
    rw [he']
    apply unit E.J (neg E hJ) _ _ x
    rw [← he',he]
    exact z.prop
  have h₀ : (0 : ℂ) ∈ params f x y := by simpa [params]
  have h₁ : (1 : ℂ) ∈ params f x y := by simpa [params]
  have hg := S.scalar_connected ψ E.central (fun z : params f x y ↦ g z.val)
    ((continuous E hJ f d e).comp continuous_subtypeVal) hu ⟨0,h₀⟩
      (by simp [g,curve]) ⟨1,h₁⟩
  refine ⟨g 1,hg,hu ⟨1,h₁⟩,by simpa only [one_smul,add_sub_cancel] using he 1,?_⟩
  intro v hv
  unfold g
  rw [curve_apply]
  have hv₁ : f v = 0 := hf hv
  have hv₂ : f (E.J v) = 0 := hf (hp v hv)
  simp [step,hv₁,hv₂]

end Quaternionic
end Siegel
end Compact
end BMSZ.Analysis.OpenCell
