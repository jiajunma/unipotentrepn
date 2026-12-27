import CombUnipotent.Analysis.OpenCellCompactHaarWord

/-! # Full-rank independent axes in coordinates indexed by a finite type -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
namespace MatrixBox
open scoped Pointwise
open ContinuousLinearMap
variable {K W E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : K →* (W →L[ℝ] W)} {n : ℕ}


omit [IsTopologicalGroup K] [FiniteDimensional ℝ W] in
theorem convert {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (e : E ≃L[ℝ] D) (T : K → W →L[ℝ] W) (u : D → K)
    (S : Extension.MatrixFrame T (u ∘ e)) : Nonempty (Extension.MatrixFrame T u) := by
  refine ⟨⟨(e : E →L[ℝ] D).comp S.proj,(e.symm.trans S.rank).trans e,?_,?_⟩⟩
  · obtain ⟨s,hs,hi⟩ := S.local_inj
    exact ⟨s,hs,fun x hx y hy he ↦ hi hx hy (e.injective he)⟩
  · have h : HasStrictFDerivAt (S.proj ∘ T ∘ (u ∘ e)) (S.rank : E →L[ℝ] E)
        (e.symm 0) := by rw [map_zero]; exact S.tangent
    have hm := (e.hasStrictFDerivAt).comp (0:D) (h.comp 0 e.symm.hasStrictFDerivAt)
    simp only [Function.comp_apply,e.apply_symm_apply] at hm
    exact hm

variable (V : Submodule ℝ (W →L[ℝ] W))

omit [IsTopologicalGroup K] in
theorem basis (b : Module.Basis (Fin n) ℝ V)
    (d : Fin n → ℝ → K) (hd : ∀ i, Direction (d i))
    (hx : ∀ i t, T (d i t) = NormedSpace.exp (t • (b i).val)) :
    HasStrictFDerivAt (T ∘ word d ∘ b.equivFun.toContinuousLinearEquiv) V.subtypeL 0 := by
  let L := fun i ↦ (b.coord i).toContinuousLinearMap
  let g := fun i ↦ (toSpanSingleton ℝ (b i).val).comp (L i)
  have hh : (∑ i, g i) = V.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    have hm (s : Finset (Fin n)) :
        (∑ i ∈ s,g i) x = V.subtype (∑ i ∈ s,b.repr x i • b i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.sum_insert hi,add_apply,map_add,ih]
        rfl
    rw [hm,b.sum_repr]
    rfl
  have h := deriv (E := ↥V) T d hd (fun i ↦ (b i).val) hx L
  have hh' : (∑ i, (toSpanSingleton ℝ (b i).val).comp (L i)) = V.subtypeL := hh
  rw [hh'] at h
  have he : (T ∘ word d ∘ b.equivFun.toContinuousLinearEquiv) =
      fun x ↦ T (word d (fun i ↦ L i x)) := by
    ext x
    change T (word d (b.equivFun x)) _ = _
    rw [Module.Basis.equivFun_apply]
    rfl
  rw [he]
  exact h

variable [T1Space K]
theorem frame (T : K →* (W →L[ℝ] W)) (hc : IsProperMap T) (hk : {g | T g = 1}.Finite)
    (hr : ∀ᶠ g in 𝓝 1, Cayley.read (T g) ∈ V)
    (he : ∀ X ∈ V, ∀ t : ℝ, NormedSpace.exp (t • X) ∈ Set.range T) :
    ∃ d : Fin (Module.finrank ℝ V) → ℝ → K, (∀ i, Direction (d i)) ∧
      Nonempty (Extension.MatrixFrame T (word d)) := by
  let b := Module.finBasis ℝ V
  choose d hd hx using fun i ↦ OneParam.direction T V hc.isClosedMap hk he (b i)
  obtain ⟨S⟩ := Cayley.frame V T _ hc.continuous (Cayley.local_inj hk) hr (basis V b d hd hx)
  exact ⟨d,hd,convert (E := ↥V) b.equivFun.toContinuousLinearEquiv T (word d) S⟩

end MatrixBox

end Compact
end BMSZ.Analysis.OpenCell
