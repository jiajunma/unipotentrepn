import CombUnipotent.Symmetric.MarkedIntegralWeight
import CombUnipotent.Symmetric.MarkedParityPerm

/-! # Coroot integrality and equality of cosets for doubled integral weights -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Equiv BMSZ.Counting.Continuation.AV

attribute [local instance 100] LieRing.ofAssociativeRing

theorem half_sub_eq (x y z : ℤ) :
    (x : ℂ) / 2 - (y : ℂ) / 2 = (z : ℂ) ↔ x - y = 2 * z := by
  rw [← sub_div, div_eq_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm (z : ℂ)]
  norm_cast

theorem half_sub_integral (x y : ℤ) :
    (∃ z : ℤ, (x : ℂ) / 2 - (y : ℂ) / 2 = (z : ℂ)) ↔ x % 2 = y % 2 := by
  simp only [half_sub_eq]
  constructor
  · rintro ⟨z, hz⟩
    omega
  · intro h
    exact ⟨(x-y)/2, by omega⟩

variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (B : Basis (Fin n) ℂ V) (a : S n)

def halfWeight (w : Fin n → ℤ) : (flag B a).Weight :=
  numberedWeight B a (fun i ↦ (w i : ℂ) / 2)

theorem halfWeight_axis (w : Fin n → ℤ) (i : Fin n) :
    halfWeight B a w (basisAxis B i) = (w (a i) : ℂ) / 2 :=
  numberedWeight_axis B a (fun i ↦ (w i : ℂ) / 2) i

theorem integral_iff (w : Fin n → ℤ) (i j : Fin n) :
    (roots B a).integral (halfWeight B a w) (root B i j) ↔ w (a i) % 2 = w (a j) % 2 := by
  change (∃ z : ℤ, halfWeight B a w ((roots B a).coroot (root B i j)) = ↑z) ↔ _
  rw [roots_coroot]
  change (∃ z : ℤ, numberedWeight B a (fun i ↦ (w i : ℂ) / 2) (dualRoot B i j) = ↑z) ↔ _
  rw [numberedWeight_coroot]
  exact half_sub_integral _ _

theorem integral_at (w : Fin n → ℤ) (k l : Fin n) (h : k < l) :
    (roots B a).integral (halfWeight B a w) (positiveAt B a k l h).val ↔ w k % 2 = w l % 2 := by
  have he := integral_iff B a w (a.symm k) (a.symm l)
  rw [a.apply_symm_apply, a.apply_symm_apply] at he
  exact he

theorem halfWeight_sub (v w β : Fin n → ℤ) :
    halfWeight B a v - halfWeight B a w = integralWeight B a β ↔
      ∀ i, v i - w i = 2 * β i := by
  constructor
  · intro e k
    obtain ⟨i, rfl⟩ := a.surjective k
    have he := DFunLike.congr_fun e (basisAxis B i)
    change halfWeight B a v (basisAxis B i) - halfWeight B a w (basisAxis B i) =
      numberedWeight B a (fun k ↦ (β k : ℂ)) (basisAxis B i) at he
    rw [halfWeight_axis, halfWeight_axis, numberedWeight_axis] at he
    exact (half_sub_eq _ _ _).mp he
  · intro h
    apply weight_ext B
    intro i
    change halfWeight B a v (basisAxis B i) - halfWeight B a w (basisAxis B i) =
      numberedWeight B a (fun k ↦ (β k : ℂ)) (basisAxis B i)
    rw [halfWeight_axis, halfWeight_axis, numberedWeight_axis]
    exact (half_sub_eq _ _ _).mpr (h (a i))

theorem halfWeight_translate (w β : Fin n → ℤ) :
    halfWeight B a (translateWeight w β) = halfWeight B a w + integralWeight B a β := by
  rw [add_comm, ← sub_eq_iff_eq_add, halfWeight_sub]
  intro i
  simp [translateWeight]

theorem difference_mem (v w : Fin n → ℤ) :
    halfWeight B a v - halfWeight B a w ∈ (lattice B a).Q ↔
      ∀ i, v i % 2 = w i % 2 := by
  constructor
  · rintro ⟨β, e⟩ i
    have := (halfWeight_sub B a v w β).mp e.symm i
    omega
  · intro h
    refine ⟨fun i ↦ (v i - w i) / 2, ((halfWeight_sub B a _ _ _).mpr ?_).symm⟩
    intro i
    have := h i
    omega

theorem coset_iff (v w : Fin n → ℤ) :
    halfWeight B a v ∈ (lattice B a).coset (halfWeight B a w) ↔
      ∀ i, v i % 2 = w i % 2 := by
  rw [← difference_mem B a]
  constructor
  · rintro ⟨q, hq⟩
    change halfWeight B a w + q.val = halfWeight B a v at hq
    rw [← hq, add_sub_cancel_left]
    exact q.property
  · intro h
    exact ⟨⟨_, h⟩, add_sub_cancel _ _⟩

theorem weyl_halfWeight (g : S n) (w : Fin n → ℤ) :
    (weylEquiv B a g).val (halfWeight B a w) = halfWeight B a (arrange g.symm w) :=
  weylEquiv_apply B a g (fun i ↦ (w i : ℂ) / 2)

theorem stabilizer_iff (w : Fin n → ℤ) (g : S n) :
    weylEquiv B a g ∈ (lattice B a).stabilizer (halfWeight B a w) ↔ g ∈ parityGroup w := by
  change (weylEquiv B a g).val (halfWeight B a w) - halfWeight B a w ∈ (lattice B a).Q ↔ _
  rw [weyl_halfWeight, difference_mem]
  exact (parityGroup w).inv_mem_iff (x := g)

end BMSZ.Counting.Symmetric.Marked.Cartan
