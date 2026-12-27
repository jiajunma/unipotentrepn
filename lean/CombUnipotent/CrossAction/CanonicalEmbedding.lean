import CombUnipotent.CrossAction.CanonicalTensor

/-! # An embedding preserving the bar operation matches canonical columns -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Module Finset
open scoped Classical TensorProduct LaurentPolynomial

namespace Canonical

variable {A B : Type} (m : A ↪ B)

/-- Zero extension on the normalized standard basis. -/
def place (x : A → Ring) : B → Ring := Function.extend m x 0

@[simp] theorem placed (x : A → Ring) (i : A) : place m x (m i) = x i :=
  m.injective.extend_apply x 0 i

theorem off (x : A → Ring) {k : B} (h : k ∉ Set.range m) : place m x k = 0 :=
  Function.extend_apply' (f := m) x (0 : B → Ring) k h

theorem place_ext (x : A → Ring) (y : B → Ring) (on : ∀ i, y (m i) = x i)
    (out : ∀ k ∉ Set.range m, y k = 0) : place m x = y := by
  ext j
  by_cases h : j ∈ Set.range m
  · obtain ⟨i,rfl⟩ := h
    rw [placed,on]
  rw [off _ _ h,out _ h]

theorem place_add (x y : A → Ring) : place m (x+y) = place m x + place m y :=
  place_ext _ _ _ (by simp) (fun k hk ↦ by simp [off _ _ hk])

theorem place_smul (a : Ring) (x : A → Ring) : place m (a • x) = a • place m x :=
  place_ext _ _ _ (by simp) (fun k hk ↦ by simp [off _ _ hk])

variable [Fintype A] [Fintype B]

namespace Table
variable {m} {b : Table A} {t : Table B}

def Preserves (m : A ↪ B) (b : Table A) (t : Table B) : Prop :=
  ∀ x, place m (b.bar x) = t.bar (place m x)

theorem from_columns (h : ∀ i, place m (b.B i) = t.B (m i)) : Preserves m b t := by
  intro x
  ext k : 1
  have he : t.bar (place m x) k =
      ∑ i, LaurentPolynomial.invert (x i) * place m (b.B i) k := by
    symm
    exact Fintype.sum_of_injective m m.injective _ _
      (fun j hj ↦ by simp [off _ _ hj]) (fun i ↦ by rw [placed,h])
  rw [he]
  by_cases hk : k ∈ Set.range m
  · obtain ⟨i,rfl⟩ := hk
    simp only [placed,bar]
  simp [off _ _ hk]

theorem Preserves.lift (h : Preserves m b t) {x : A → Ring} {i : A} (hx : b.Lift i x) :
    t.Lift (m i) (place m x) := by
  refine ⟨(h x).symm.trans (congrArg _ hx.1),fun j ↦ ?_⟩
  by_cases hj : j ∈ Set.range m
  · obtain ⟨a,rfl⟩ := hj
    simpa only [placed,EmbeddingLike.apply_eq_iff_eq] using hx.2 a
  rw [off _ _ hj,ite_eq_right (fun e ↦ hj ⟨_,e⟩),sub_zero]
  exact Negative.zero

theorem Preserves.column (h : Preserves m b t) {x : A → Ring} {y : B → Ring} {i : A}
    (hx : b.Lift i x) (hy : t.Lift (m i) y) : place m x = y :=
  t.unique (h.lift hx) hy

end Table

end Canonical

end BMSZ.Counting.CrossAction
