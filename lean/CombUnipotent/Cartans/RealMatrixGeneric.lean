import CombUnipotent.Cartans.RealMatrixSimple

/-! # Choosing a Lie algebra element that separates all natural weights -/

noncomputable section

namespace BMSZ.Counting.RealMatrix.Regular
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Module Module.End

variable {U I : Type} [AddCommGroup U] [Module ℝ U]

/-- Avoid a finite collection of complex-valued real linear hyperplanes.
The ambient real vector space may have arbitrary dimension. -/
theorem avoid (f : I → U →ₗ[ℝ] ℂ) (s : Finset I) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ u : U, ∀ i ∈ s, f i u ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x,hx⟩ := ih (fun i hi ↦ hf i (mem_insert_of_mem hi))
    obtain ⟨y,hy⟩ : ∃ y, f a y ≠ 0 := by
      by_contra! h
      exact hf a (mem_insert_self _ _) (LinearMap.ext h)
    have hp (i : {i // i ∈ insert a s}) :
        ∃ c : ℂ, ∀ t : ℝ, f i.val (x + t • y) = 0 → (t:ℂ) = c := by
      refine ⟨-f i.val x / f i.val y,fun t ht ↦ ?_⟩
      rw [map_add,map_smul,Complex.real_smul] at ht
      have hn : f i.val y ≠ 0 := by
        rcases mem_insert.mp i.property with hi|hi
        · rw [hi]
          exact hy
        · intro hz
          rw [hz,mul_zero,add_zero] at ht
          exact hx i hi ht
      exact (eq_div_iff hn).mpr (eq_neg_of_add_eq_zero_right ht)
    choose c hc using hp
    obtain ⟨t,ht⟩ : ∃ t : ℝ, (t:ℂ) ∉ Set.range c := by
      by_contra! h
      exact Set.infinite_range_of_injective Complex.ofReal_injective
        ((Set.finite_range c).subset (Set.range_subset_iff.mpr h))
    exact ⟨x + t • y,fun i hi he ↦ ht ⟨⟨i,hi⟩,(hc ⟨i,hi⟩ t he).symm⟩⟩

theorem generic [Fintype I] (f : I → U →ₗ[ℝ] ℂ) (hf : Function.Injective f) :
    ∃ u : U, Function.Injective (fun i ↦ f i u) := by
  let s := univ.filter (fun z : I × I ↦ z.1 ≠ z.2)
  obtain ⟨u,hu⟩ := avoid (fun z : I × I ↦ f z.1 - f z.2) s
    (fun z hz ↦ sub_ne_zero.mpr (hf.ne (mem_filter.mp hz).2))
  exact ⟨u,fun i j h ↦ by
    by_contra hn
    exact hu (i,j) (mem_filter.mpr ⟨mem_univ _,hn⟩) (sub_eq_zero.mpr h)⟩

end BMSZ.Counting.RealMatrix.Regular
