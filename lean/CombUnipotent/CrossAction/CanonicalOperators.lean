import CombUnipotent.CrossAction.CanonicalEmbedding
import CombUnipotent.CrossAction.CanonicalAlgorithm

/-! # Transport the standard action and bar operation along a matched submodule -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

open LaurentPolynomial (invert)

variable {A B : Type} [Fintype A] [Fintype B]

def act (H : A → A → Ring) (x : A → Ring) (i : A) := ∑ j, x j * H j i

theorem place_act {m : A ↪ B} {H : A → A → Ring} {K : B → B → Ring}
    (h : ∀ i, place m (H i) = K (m i)) (x : A → Ring) :
    place m (act H x) = act K (place m x) := by
  ext k : 1
  have he : act K (place m x) k = ∑ i, x i * place m (H i) k := by
    symm
    exact Fintype.sum_of_injective m m.injective _ _
      (fun j hj ↦ by simp [off _ _ hj]) (fun i ↦ by rw [placed,h])
  rw [he]
  by_cases hk : k ∈ Set.range m
  · obtain ⟨i,rfl⟩ := hk
    simp only [placed,act]
  simp [off _ _ hk]

omit [Fintype A] [Fintype B] in
theorem place_seed (m : A ↪ B) (i : A) :
    place m (Table.seed i) = Table.seed (m i) := by
  apply place_ext
  · simp [Table.seed]
  exact fun j hj ↦ ite_eq_right (fun e ↦ hj ⟨_,e⟩)

namespace Table
variable (b : Table A)

theorem bar_seed (i : A) : b.bar (seed i) = b.B i := by
  ext j : 1
  rw [bar,Finset.sum_eq_single i]
  · simp [seed]
  · intro k _ hk
    simp [seed,hk.symm]
  simp

theorem bar_smul (a : Ring) (x : A → Ring) : b.bar (a • x) = invert a • b.bar x := by
  ext i : 1
  simp only [bar,Pi.smul_apply,smul_eq_mul,map_mul,mul_assoc,mul_sum]

theorem bar_zero : b.bar 0 = 0 := by ext i : 1; simp [bar]

theorem preserves_of_seeds {t : Table B} {m : A ↪ B}
    (h : ∀ i, place m (b.bar (seed i)) = t.bar (place m (seed i))) :
    Preserves m b t :=
  from_columns fun i ↦ by simpa only [place_seed,bar_seed] using h i

end Table

end Canonical

end BMSZ.Counting.CrossAction
