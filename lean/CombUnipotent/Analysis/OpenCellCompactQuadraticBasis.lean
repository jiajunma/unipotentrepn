import CombUnipotent.Analysis.OpenCellCompactRadicalInput

/-! # The matrix of an operator in a conjugate basis -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped InnerProductSpace ComplexConjugate
namespace Siegel
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι]
  (J : V →ₗ⋆[ℂ] V) (b : Module.Basis ι ℂ V)

theorem transported [FiniteDimensional ℂ V] (hJ : Function.Surjective J) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ i, e (b i) = J (b i) := by
  let T := b.constr ℂ (fun i ↦ J (b i))
  have hb (i) : T (b i) = J (b i) := by simp [T]
  have hs : Function.Surjective T := by
    intro v
    obtain ⟨w,rfl⟩ := hJ v
    refine ⟨∑ i, conj (b.repr w i) • b i,?_⟩
    calc
      _ = ∑ i, conj (b.repr w i) • J (b i) := by simp only [map_sum,map_smul,hb]
      _ = J (∑ i, b.repr w i • b i) := by simp only [map_sum,map_smulₛₗ]
      _ = J w := by rw [b.sum_repr]
  exact ⟨LinearEquiv.ofBijective T ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩,hb⟩

theorem conjugate_entries (c : Module.Basis ι ℂ V) (hc : ∀ i, c i = J (b i))
    (x : V) (i : ι) : c.repr (J x) i = conj (b.repr x i) := by
  have he : J x = ∑ i, conj (b.repr x i) • c i := by
    calc
      _ = J (∑ i, b.repr x i • b i) := by rw [b.sum_repr]
      _ = _ := by simp only [map_sum,map_smulₛₗ,hc]
  rw [he]
  change c.coord i _ = _
  simp [Module.Basis.coord_apply,Finsupp.single_apply]

theorem det_fixed [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V)
    (hJ : Function.Surjective J) (h : ∀ x, f (J x) = J (f x)) :
    conj (LinearMap.det f) = LinearMap.det f := by
  let b := Module.finBasis ℂ V
  obtain ⟨e,he⟩ := transported J b hJ
  let c := b.map e
  have hc (i) : c i = J (b i) := he i
  have hm : (starRingEnd ℂ).mapMatrix (LinearMap.toMatrix b b f) = LinearMap.toMatrix c c f := by
    ext i j
    change conj (LinearMap.toMatrix b b f i j) = _
    rw [LinearMap.toMatrix_apply,LinearMap.toMatrix_apply,hc,h,conjugate_entries J b c hc]
  rw [← LinearMap.det_toMatrix b f,RingHom.map_det,hm,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix]

end Siegel
end Compact
end BMSZ.Analysis.OpenCell
