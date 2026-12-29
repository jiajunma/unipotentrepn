import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-! # Coordinate and trace identities on arbitrary finite-dimensional modules -/

namespace BMSZ.Analysis.OpenCell.Reductive
open LinearMap Finset
open scoped Classical

theorem nil_commuting_trace {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {X Y : Module.End ℂ V} (hn : IsNilpotent X)
    (hc : Commute X Y) :
  trace ℂ V (Y * X) = 0 := by
  exact (isNilpotent_trace_of_isNilpotent (hc.symm.isNilpotent_mul_left hn)).eq_zero

theorem trace_transfer {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (g h X Y : Module.End ℂ V) :
  trace ℂ V (X * (g * Y * h)) = trace ℂ V ((h * X * g) * Y) := by
  calc
    trace ℂ V (X * (g * Y * h)) = trace ℂ V ((X * (g * Y)) * h) := by
      simp only [mul_assoc]
    _ = trace ℂ V (h * (X * (g * Y))) := by
      rw [trace_mul_comm]
    _ = trace ℂ V ((h * X * g) * Y) := by
      simp only [mul_assoc]

theorem trace_coordinates {L ι : Type} [AddCommGroup L] [Module ℝ L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ L) (C : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (u : ι → L)
    (h : ∀ i j, C (u i) (b j) = if i = j then 1 else 0)
    (i : ι)
    (X : L) :
  C (u i) X = b.repr X i := by
  have hC : C (u i) = b.coord i := by
    apply b.ext
    intro j
    rw [h i j]
    simp [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  calc
    C (u i) X = b.coord i X := by rw [hC]
    _ = b.repr X i := by simp [Module.Basis.coord_apply]

theorem trace_backward {L ι : Type} [AddCommGroup L] [Module ℝ L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ L) (C : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (u : ι → L)
    (hc : ∀ i X, C (u i) X = b.repr X i)
    (hs : ∀ X Y, C X Y = C Y X)
    (X : L) :
  ∑ i, C (b i) X • u i = X := by
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  calc
    b.repr (∑ i, C (b i) X • u i) j =
        C (u j) (∑ i, C (b i) X • u i) := (hc j _).symm
    _ = ∑ i, C (b i) X * C (u j) (u i) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, smul_eq_mul]
    _ = ∑ i, C (b i) X * b.repr (u j) i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hs (u j) (u i), hc i (u j)]
    _ = C X (u j) := by
      calc
        ∑ i, C (b i) X * b.repr (u j) i =
            ∑ i, b.repr (u j) i * C X (b i) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← hs X (b i)]
          exact mul_comm _ _
        _ = C X (∑ i, b.repr (u j) i • b i) := by
          rw [map_sum]
          simp only [map_smul, smul_eq_mul]
        _ = C X (u j) := by rw [b.sum_repr (u j)]
    _ = C (u j) X := hs X (u j)
    _ = b.repr X j := hc j X

theorem orthogonal_positive {L ι : Type} [AddCommGroup L] [Module ℝ L] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ L) (C : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (hc : ∀ i X, C (b i) X = b.repr X i) {X : L} (hX : X ≠ 0) :
  0 < C X X := by
  have hex : ∃ i, b.repr X i ≠ 0 := by
    by_contra h
    apply hX
    apply b.repr.injective
    apply Finsupp.ext
    intro j
    simp only [map_zero, zero_apply]
    by_contra hj
    exact h ⟨j, hj⟩
  obtain ⟨i, hi⟩ := hex
  have hC : C X X = ∑ j, (b.repr X j) ^ 2 := by
    calc
      C X X = C (∑ j, b.repr X j • b j) X := by rw [b.sum_repr X]
      _ = ∑ j, C (b.repr X j • b j) X := by
        rw [map_sum, LinearMap.sum_apply]
      _ = ∑ j, (b.repr X j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hc, pow_two]
  rw [hC]
  apply Finset.sum_pos'
  · intro j hj
    exact sq_nonneg _
  · exact ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩

theorem trace_exchange {L ι : Type} [AddCommGroup L] [Module ℝ L] [Fintype ι] [DecidableEq ι]
    {E : Type} [AddCommGroup E] [Module ℝ E] (a u : ι → L) (C : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (s t : L →ₗ[ℝ] L)
    (hf : ∀ X, ∑ i, C (u i) X • a i = X)
    (hb : ∀ X, ∑ i, C (a i) X • u i = X)
    (ha : ∀ X Y, C X (s Y) = C Y (t X))
    (F : L →ₗ[ℝ] L →ₗ[ℝ] E) :
  ∑ i, F (s (a i)) (u i) = ∑ i, F (a i) (t (u i)) := by
  calc
    ∑ i, F (s (a i)) (u i) =
        ∑ i, ∑ j, C (u j) (s (a i)) • F (a j) (u i) := by
      apply Finset.sum_congr rfl
      intro i hi
      calc
        F (s (a i)) (u i) =
            F (∑ j, C (u j) (s (a i)) • a j) (u i) := by rw [hf]
        _ = ∑ j, C (u j) (s (a i)) • F (a j) (u i) := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ j, ∑ i, C (u j) (s (a i)) • F (a j) (u i) := by
      rw [Finset.sum_comm]
    _ = ∑ j, ∑ i, C (a i) (t (u j)) • F (a j) (u i) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [ha]
    _ = ∑ j, F (a j) (t (u j)) := by
      apply Finset.sum_congr rfl
      intro j hj
      calc
        ∑ i, C (a i) (t (u j)) • F (a j) (u i) =
            F (a j) (∑ i, C (a i) (t (u j)) • u i) := by
          simp only [map_sum, map_smul]
        _ = F (a j) (t (u j)) := by rw [hb]

end BMSZ.Analysis.OpenCell.Reductive
