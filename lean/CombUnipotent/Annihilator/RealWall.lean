import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # A real projection controlling all integral levels
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.RealWall
open scoped Classical

theorem avoid_slope {I : Type*} [Countable I] (z : I → ℂ) (hu : ¬(Set.univ : Set ℝ).Countable) :
  ∃ t : ℝ, ∀ i : I, (z i).re + t * (z i).im = 0 → z i = 0 := by
  classical
  let f : I → ℝ := fun i => (-(z i).re) / (z i).im
  have hex : ∃ t : ℝ, t ∉ Set.range f := by
    by_contra h
    have heq : Set.range f = (Set.univ : Set ℝ) := by
      apply Set.eq_univ_of_forall
      intro x
      by_contra hx
      exact h ⟨x, hx⟩
    apply hu
    rw [← heq]
    exact Set.countable_range f
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ?_⟩
  intro i hi
  have him : (z i).im = 0 := by
    by_contra him
    apply ht
    refine ⟨i, ?_⟩
    dsimp only [f]
    rw [div_eq_iff him]
    linarith
  have hre : (z i).re = 0 := by
    rw [him] at hi
    linarith
  apply Complex.ext
  · simpa using hre
  · simpa using him

theorem shift_gap (x y : ℝ) (hx : x < y) (hy : y < (⌊x⌋ : ℝ) + 1) (k : ℤ) :
  y - (k : ℝ) ≠ 0 ∧ 0 ≤ (x - (k : ℝ)) / (y - (k : ℝ)) := by
  by_cases hk : k ≤ ⌊x⌋
  · have hkx : (k : ℝ) ≤ x := Int.le_floor.mp hk
    have hden : 0 < y - (k : ℝ) := by linarith
    refine ⟨ne_of_gt hden, div_nonneg (by linarith) (by linarith)⟩
  · have hflt : ⌊x⌋ + 1 ≤ k := by omega
    have hflt' : (⌊x⌋ : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast hflt
    have hyk : y < (k : ℝ) := by linarith
    have hxk : x < (k : ℝ) := by linarith
    have hden : y - (k : ℝ) < 0 := by linarith
    exact ⟨ne_of_lt hden, div_nonneg_of_nonpos (by linarith) (by linarith)⟩

theorem finite_crossings {I : Type*} [Finite I] (x y : I → ℝ) :
  {p : I × ℤ | (x p.1 - (p.2 : ℝ)) / (y p.1 - (p.2 : ℝ)) < 0}.Finite := by
  let f : I → Set (I × ℤ) := fun i =>
    (fun k : ℤ => (i, k)) '' Set.Icc ⌊min (x i) (y i)⌋ ⌈max (x i) (y i)⌉
  have hf : ∀ i, (f i).Finite := by
    intro i
    exact (Set.finite_Icc _ _).image _
  have hfin : (⋃ i, f i).Finite := Set.finite_iUnion hf
  apply hfin.subset
  rintro ⟨i, k⟩ hp
  change (x i - (k : ℝ)) / (y i - (k : ℝ)) < 0 at hp
  have hmin : min (x i) (y i) ≤ (k : ℝ) := by
    by_contra h
    have hk : (k : ℝ) < min (x i) (y i) := not_le.mp h
    have hx : (k : ℝ) < x i := lt_of_lt_of_le hk (min_le_left _ _)
    have hy : (k : ℝ) < y i := lt_of_lt_of_le hk (min_le_right _ _)
    have hnonneg : 0 ≤ (x i - (k : ℝ)) / (y i - (k : ℝ)) :=
      div_nonneg (by linarith) (by linarith)
    linarith
  have hmax : (k : ℝ) ≤ max (x i) (y i) := by
    by_contra h
    have hk : max (x i) (y i) < (k : ℝ) := not_le.mp h
    have hx : x i < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
    have hy : y i < (k : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk
    have hnonneg : 0 ≤ (x i - (k : ℝ)) / (y i - (k : ℝ)) :=
      div_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hk_lower : ⌊min (x i) (y i)⌋ ≤ k := by
    exact_mod_cast (Int.floor_le (min (x i) (y i))).trans hmin
  have hk_upper : k ≤ ⌈max (x i) (y i)⌉ := by
    exact_mod_cast hmax.trans (Int.le_ceil (max (x i) (y i)))
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  change (i, k) ∈ (fun k : ℤ => (i, k)) ''
    Set.Icc ⌊min (x i) (y i)⌋ ⌈max (x i) (y i)⌉
  exact ⟨k, Set.mem_Icc.mpr ⟨hk_lower, hk_upper⟩, rfl⟩

theorem project_change (t : ℝ) (x y : ℂ) (m : ℤ) :
  (x - y * (m : ℂ)).re + t * (x - y * (m : ℂ)).im = (x.re + t*x.im) - (m : ℝ) * (y.re + t*y.im) := by
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

end BMSZ.Counting.Continuation.AV.RealWall
