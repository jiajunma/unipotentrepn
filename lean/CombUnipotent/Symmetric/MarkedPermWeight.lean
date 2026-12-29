import CombUnipotent.Symmetric.MarkedOrderWeight

/-! # Permutations of the abstract letters on the actual dual Cartan -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module Equiv

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  (B : Basis (Fin n) K V) (a : S n)

/-- Coordinates are indexed by positions in the abstract flag. -/
def numberedWeight : (Fin n → K) ≃ₗ[K] Dual K (diagonalLie B) :=
  (LinearEquiv.funCongrLeft K K a).trans (weightEquiv B)

theorem numberedWeight_eq (w : Fin n → K) :
    numberedWeight B a w = xiDual B a (abstractWeight w) := (xi_weight B a w).symm

theorem numberedWeight_axis (w : Fin n → K) (i : Fin n) :
    numberedWeight B a w (basisAxis B i) = w (a i) := weight_axis B (w ∘ a) i

theorem numberedWeight_coroot (w : Fin n → K) (i j : Fin n) :
    numberedWeight B a w (dualRoot B i j) = w (a i) - w (a j) := weight_coroot B (w ∘ a) i j

def permuteWeight (g : S n) : Dual K (diagonalLie B) ≃ₗ[K] Dual K (diagonalLie B) :=
  (numberedWeight B a).symm.trans
    ((LinearEquiv.funCongrLeft K K g.symm).trans (numberedWeight B a))

theorem permuteWeight_apply (g : S n) (w : Fin n → K) :
    permuteWeight B a g (numberedWeight B a w) = numberedWeight B a (w ∘ g.symm) := by
  rw [permuteWeight, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

def permWeight : S n →* (Dual K (diagonalLie B) ≃ₗ[K] Dual K (diagonalLie B)) where
  toFun := permuteWeight B a
  map_one' := by
    apply LinearEquiv.ext
    intro ν
    obtain ⟨w, rfl⟩ := (numberedWeight B a).surjective ν
    rw [permuteWeight_apply]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro ν
    obtain ⟨w, rfl⟩ := (numberedWeight B a).surjective ν
    change _ = permuteWeight B a g (permuteWeight B a h (numberedWeight B a w))
    rw [permuteWeight_apply, permuteWeight_apply, permuteWeight_apply]
    rfl

theorem permWeight_apply (g : S n) (w : Fin n → K) :
    permWeight B a g (numberedWeight B a w) = numberedWeight B a (w ∘ g.symm) :=
  permuteWeight_apply B a g w

theorem permWeight_injective : Function.Injective (permWeight B a) := by
  intro g h e
  have he : g.symm = h.symm := by
    apply Equiv.ext
    intro i
    let w : Fin n → K := Pi.single (g.symm i) 1
    have hw := permWeight_apply B a g w
    rw [e, permWeight_apply] at hw
    have hf := congrFun ((numberedWeight B a).injective hw) i
    by_contra hn
    simp [w, Ne.symm hn] at hf
  exact congrArg Equiv.symm he

theorem permWeight_swap (i j : Fin n) (ν : Dual K (diagonalLie B)) :
    permWeight B a (swap (a i) (a j)) ν = ν - ν (dualRoot B i j) • root B i j := by
  obtain ⟨w, rfl⟩ := (numberedWeight B a).surjective ν
  apply weight_ext B
  intro k
  rw [permWeight_apply, numberedWeight_axis, LinearMap.sub_apply, numberedWeight_axis,
    LinearMap.smul_apply, numberedWeight_coroot, root_apply, coordinate_axis, coordinate_axis]
  by_cases h : i = j
  · subst j
    simp
  by_cases hi : k = i
  · subst k
    simp [Ne.symm h]
  by_cases hj : k = j
  · subst k
    simp [h]
  simp [swap_apply_def, hi, hj, Ne.symm hi, Ne.symm hj]

end BMSZ.Counting.Symmetric.Marked.Cartan
