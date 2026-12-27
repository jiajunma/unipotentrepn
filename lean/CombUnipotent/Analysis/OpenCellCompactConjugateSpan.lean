import CombUnipotent.Analysis.OpenCellCompactConjugateAttain

/-! # Adjoint coordinates from a spanning system of three kinds of axes -/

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


open ContinuousLinearMap
variable (V : Submodule ℝ (W →L[ℝ] W))
omit [IsTopologicalGroup H] in
theorem span_three
    (h : ∀ X ∈ V, ∃ L N R, X = L + N + R ∧
      (∃ d ∈ Y, ∀ t, T (d t) = NormedSpace.exp (t • L)) ∧
      (∃ d ∈ Y, ∀ t, T (d t) = NormedSpace.exp (t • N)) ∧
      (∃ d ∈ Y, ∀ t, T (d t) = NormedSpace.exp (t • R)))
    (hd : ∀ d ∈ Y, Direction d) :
    Realized (E := ↥V) T Y V.subtypeL := by
  let b := Module.finBasis ℝ V
  let l := fun i ↦ (b.coord i).toContinuousLinearMap
  let g := fun i ↦ (toSpanSingleton ℝ (b i).val).comp (l i)
  have hh : (∑ i, g i) = V.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    have hm (s : Finset (Fin (Module.finrank ℝ V))) :
        (∑ i ∈ s,g i) x = V.subtype (∑ i ∈ s,b.repr x i • b i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi,add_apply,map_add,ih]
        rfl
    rw [hm,b.sum_repr]
    rfl
  rw [← hh]
  apply Realized.sum
  intro i
  obtain ⟨L,N,R,hX,⟨d,hm,he⟩,⟨d',hm',he'⟩,⟨d'',hm'',he''⟩⟩ := h _ (b i).prop
  have h₁ := axis (E := ↥V) L (l i) (hd d hm) hm he
  have h₂ := axis (E := ↥V) N (l i) (hd d' hm') hm' he'
  have h₃ := axis (E := ↥V) R (l i) (hd d'' hm'') hm'' he''
  have heq : g i = (toSpanSingleton ℝ L).comp (l i) + (toSpanSingleton ℝ N).comp (l i) +
      (toSpanSingleton ℝ R).comp (l i) := by
    apply ContinuousLinearMap.ext
    intro x
    change l i x • (b i).val = l i x • L + l i x • N + l i x • R
    rw [hX,smul_add,smul_add]
  rw [heq]
  exact (h₁.add h₂).add h₃

variable [T1Space H]
omit [IsTopologicalGroup K] in
theorem coordinates_of_realized (hT : Continuous T) (hi : Continuous i)
    (hP : ∀ p ∈ P, Direction p) (hY : ∀ d ∈ Y, Direction d)
    (hk : {h | T h = 1}.Finite) (hr : ∀ᶠ g in 𝓝 (1:H), Cayley.read (T g) ∈ V)
    (h : Realized (E := ↥V) T Y V.subtypeL) :
    Derivative.Coordinates i P Y := by
  obtain ⟨u,hu,hd⟩ := h
  obtain ⟨S⟩ := Cayley.frame V T u hT (Cayley.local_inj hk) hr hd
  have := FiniteDimensional.completeSpace ℝ ↥V
  exact coordinates hT hi hu S hP hY

end MatrixAdjoint

end Compact
end BMSZ.Analysis.OpenCell
