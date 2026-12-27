import CombUnipotent.Analysis.OpenCellCompactSplitMiddleExp

/-! # Differentials attained by ordered products of a prescribed set of directions -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixAdjoint
open OneParam
variable {K H : Type*} [Group K] [TopologicalSpace K] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup K] [IsTopologicalGroup H]
  {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {P : Set (ℝ → K)} {Y : Set (ℝ → H)}
  {u : E → H} {T : H →* (W →L[ℝ] W)} {i : K →* H}


def Realized (T : H →* (W →L[ℝ] W)) (Y : Set (ℝ → H)) (L : E →L[ℝ] (W →L[ℝ] W)) : Prop :=
  ∃ u, Extension.Product Y u ∧ HasStrictFDerivAt (T ∘ u) L 0

omit [IsTopologicalGroup H] in
theorem mul {v : E → H}
    (hu : Extension.Product Y u) (hv : Extension.Product Y v) :
    Extension.Product Y (fun z ↦ u z * v z) := by
  induction hv with
  | unit => simpa only [mul_one] using hu
  | step h hd hy a ih => simpa only [mul_assoc] using ih.step hd hy a

omit [IsTopologicalGroup H] [FiniteDimensional ℝ W] in
theorem Realized.zero : Realized T Y (0 : E →L[ℝ] (W →L[ℝ] W)) :=
  ⟨_,.unit,hasStrictFDerivAt_const _ _⟩

omit [IsTopologicalGroup H] [FiniteDimensional ℝ W] in
theorem Realized.add {A B : E →L[ℝ] (W →L[ℝ] W)} (h : Realized T Y A)
    (g : Realized T Y B) : Realized T Y (A+B) := by
  obtain ⟨u,hu,du⟩ := h
  obtain ⟨v,hv,dv⟩ := g
  refine ⟨_,mul hu hv,?_⟩
  have e : (T ∘ (fun z ↦ u z * v z)) = (T ∘ u) * (T ∘ v) := funext fun _ ↦ map_mul _ _ _
  rw [e]
  exact Diagonal.Forms.clm_product _ _ _ _ du dv
    (by rw [Function.comp_apply,hu.zero,map_one]) (by rw [Function.comp_apply,hv.zero,map_one])

omit [IsTopologicalGroup H] in
theorem axis (X : W →L[ℝ] W) (L : E →L[ℝ] ℝ) {d} (hd : Direction d)
    (hy : d ∈ Y) (he : ∀ t, T (d t) = NormedSpace.exp (t • X)) :
    Realized T Y ((ContinuousLinearMap.toSpanSingleton ℝ X).comp L) := by
  refine ⟨fun z ↦ d (L z),?_,OneParam.direction_derivative T he L⟩
  simpa only [one_mul] using (Extension.Product.unit.step hd hy L)

omit [IsTopologicalGroup H] [FiniteDimensional ℝ W] in
theorem Realized.sum {ι : Type*} {A : ι → E →L[ℝ] (W →L[ℝ] W)}
    (h : ∀ i, Realized T Y (A i)) (s : Finset ι) : Realized T Y (∑ i ∈ s,A i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

end MatrixAdjoint

end Compact
end BMSZ.Analysis.OpenCell
