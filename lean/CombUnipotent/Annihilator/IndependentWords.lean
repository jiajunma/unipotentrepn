import CombUnipotent.Annihilator.MonomialTest

/-! # Shifted monomials of distinct multiplicities are independent -/

noncomputable section
namespace BMSZ.Counting.Continuation.AV.Word
open Module
open scoped Classical

variable {I J : Type}


variable {D : LieData} (b : Basis I ℂ D.L) (a : I → ℂ)
    (w : J → List I) (h : D.Reductive)

include h in
theorem leading_relation (s : Finset J) (g : J → ℂ)
    (hs : ∑ j ∈ s, g j • word (D.shifted b a) (w j) = 0)
    (n : ℕ) (hn : ∀ j ∈ s, (w j).length ≤ n) (x : I → ℂ) :
    ∑ j ∈ s.filter (fun j ↦ (w j).length = n), g j * ((w j).map x).prod = 0 := by
  let F : Dual ℂ D.L := b.constr ℂ x
  have he (i : I) : F (b i) = x i := b.constr_basis ℂ x i
  obtain ⟨G,hz,ht⟩ := D.top_test b a h F n
  have hh := congrArg G hs
  rw [map_sum,map_zero] at hh
  have hne : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply mul_left_cancel₀ hne
  rw [mul_zero,Finset.mul_sum,Finset.sum_filter]
  refine Eq.trans ?_ hh
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_smul,smul_eq_mul]
  split_ifs with ht'
  · rw [ht (w j) ht']
    simp only [he]
    ring
  · rw [hz (w j) (lt_of_le_of_ne (hn _ hj) ht'),mul_zero]

include h in
theorem independent (hi : Function.Injective fun j ↦ (w j : Multiset I)) :
    LinearIndependent ℂ (fun j ↦ word (D.shifted b a) (w j)) := by
  apply linearIndependent_iff'.mpr
  intro s g hg j hj
  by_contra hn
  let u := s.filter (fun i ↦ g i ≠ 0)
  have hu : ∑ i ∈ u, g i • word (D.shifted b a) (w i) = 0 := by
    rw [← hg]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hk
    have he : g i = 0 := by
      by_contra H
      exact hk (Finset.mem_filter.mpr ⟨hi,H⟩)
    rw [he,zero_smul]
  obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image u (fun i ↦ (w i).length)
    ⟨j,Finset.mem_filter.mpr ⟨hj,hn⟩⟩
  exact (Finset.mem_filter.mp hk).2
    (separate w hi _ g (leading_relation b a w h u g hu _ hmax) k
      (Finset.mem_filter.mpr ⟨hk,rfl⟩))

end BMSZ.Counting.Continuation.AV.Word
