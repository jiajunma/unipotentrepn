import CombUnipotent.Analysis.OpenCellCompactExtensionActual

/-! # Compact conjugation of the two scalar models -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Compact
open UniformSpace Cutoff StarExact
open scoped NNReal ENNReal InnerProductSpace
open Induction Induction.Packing
namespace Extension

open scoped ComplexConjugate
variable {K : Type*} [Group K] [TopologicalSpace K] {Z : Set (ℝ → K)}

theorem conjugate_order (n : ℕ) {f : K → ℂ} (h : order Z f n) :
    order Z (fun k ↦ conj (f k)) n := by
  induction n generalizing f with
  | zero => exact Complex.continuous_conj.comp h
  | succ n ih =>
    obtain ⟨hf,h⟩ := h
    refine ⟨Complex.continuous_conj.comp hf,fun d hd ↦ ?_⟩
    obtain ⟨g,hg,h'⟩ := h d hd
    refine ⟨_,ih hg,fun k ↦ ?_⟩
    exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (h' k)

theorem conjugate_set (f) (hf : f ∈ smooth Z) : star f ∈ smooth Z :=
  fun n ↦ conjugate_order n (hf n)

variable {J : Type*} [Group J] [TopologicalSpace J] {P : Subgroup J}
  {i : K →* J} {c c' : P →* ℂ} [CompactSpace K]

def restriction (i : K →* J) (c : P →* ℂ) : P.comap i →* ℂ :=
  c.comp (i.subgroupComap P)

theorem on_compact (hP : IsClosed (P : Set J)) (hi : Continuous i)
    (hc : Continuous c) (s : P.comap i) : ‖restriction i c s‖ = 1 := by
  have h : IsClosed (P.comap i : Set K) := hP.preimage hi
  have := isCompact_iff_compactSpace.mp h.isCompact
  have ht : Continuous (restriction i c) := hc.comp ((hi.comp continuous_subtypeVal).subtype_mk _)
  obtain ⟨R,hR⟩ := (isCompact_range ht.norm).bddAbove
  have hh (x) : ‖restriction i c x‖ ≤ 1 := by
    by_contra! h
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R h
    have he : ‖restriction i c (x^n)‖ ≤ R := hR (Set.mem_range_self _)
    rw [map_pow,norm_pow] at he
    exact hn.not_ge he
  refine le_antisymm (hh s) ?_
  calc
    1 = ‖restriction i c s‖ * ‖restriction i c s⁻¹‖ := by
      rw [← norm_mul,← map_mul,mul_inv_cancel,map_one,norm_one]
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (hh _)

variable {U V : Type*}
  [AddCommGroup U] [Module ℂ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  {l : U →L[ℂ] C(K,ℂ)} {r : V →L[ℂ] C(K,ℂ)}

theorem opposite (hP : IsClosed (P : Set J)) (hi : Continuous i)
    (hc : Continuous c) (hp : ∀ s : P.comap i, restriction i c s * restriction i c' s = 1)
    (h : FullScalar l (P.comap i) (restriction i c) (smooth Z))
    (h' : FullScalar r (P.comap i) (restriction i c') (smooth Z)) :
    Opposite l r ∧ Opposite r l := by
  have he (s : P.comap i) : restriction i c' s = conj (restriction i c s) := by
    have hn : restriction i c s ≠ 0 := left_ne_zero_of_mul_eq_one (hp s)
    apply mul_left_cancel₀ hn
    rw [hp,Complex.mul_conj,Complex.normSq_eq_norm_sq,on_compact hP hi hc]
    simp
  exact ⟨h.opposite h' conjugate_set he,h'.opposite h conjugate_set (fun s ↦ by simp [he])⟩

end Extension
end Compact
end BMSZ.Analysis.OpenCell
