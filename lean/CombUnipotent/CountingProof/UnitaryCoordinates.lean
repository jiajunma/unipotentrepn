import CombUnipotent.Fock.OppositionProjection

/-! # Signed coordinate sums for the unitary cases of Counting (6.23)

The ordered direct sum puts the positive coordinates of both factors first.
The two ordinary actions can have different cover labels. In particular,
each block may be empty, with no restriction on the two signatures.
-/

noncomputable section

namespace BMSZ.Counting.Standard.UnitaryBlocks
open BMSZ.Orbit BMSZ.UnitaryFock Covariant Covariant.Signature Matrix

variable {b g : GroupLabel}

/-- Combine the two signatures and choose the cover label independently. -/
def ambient (cv : Bool) (b g : GroupLabel) : GroupLabel := (cv, b.2 + g.2)

variable {cv : Bool}

def axes (cv : Bool) (b g : GroupLabel) :
    Axis b ⊕ Axis g ≃ Axis (ambient cv b g) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

def left (v : V (ambient cv b g)) : V b := fun i ↦ v (axes cv b g (.inl i))

def right (v : V (ambient cv b g)) : V g := fun i ↦ v (axes cv b g (.inr i))

def split (cv : Bool) (b g : GroupLabel) : V (ambient cv b g) ≃ₗ[ℂ] (V b × V g) where
  toFun v := (left v, right v)
  invFun p := Sum.elim p.1 p.2 ∘ (axes cv b g).symm
  left_inv v := by
    funext i
    obtain ⟨i, rfl⟩ := (axes cv b g).surjective i
    cases i <;> simp [left, right]
  right_inv p := by
    apply Prod.ext <;> funext i <;> simp [left, right]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem split_form (v w : V (ambient cv b g)) :
    Q (ambient cv b g) v w = Q b (left v) (left w) + Q g (right v) (right w) := by
  unfold Q
  rw [← Equiv.sum_comp (axes cv b g), Fintype.sum_sum_type]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> cases i <;> rfl

def diagonal (cv : Bool) (A : Sq b) (D : Sq g) : Sq (ambient cv b g) :=
  (fromBlocks A 0 0 D).submatrix (axes cv b g).symm (axes cv b g).symm

theorem diagonal_one :
    diagonal cv (1 : Sq b) (1 : Sq g) = 1 := by
  rw [diagonal, fromBlocks_one, submatrix_one_equiv]

theorem diagonal_mul (A A' : Sq b) (D D' : Sq g) :
    diagonal cv (A * A') (D * D') = diagonal cv A D * diagonal cv A' D' := by
  simp [diagonal, submatrix_mul_equiv, fromBlocks_multiply]

theorem diagonal_det (A : Sq b) (D : Sq g) :
    (diagonal cv A D).det = A.det * D.det := by
  rw [diagonal, det_submatrix_equiv_self, det_fromBlocks_zero₂₁]

theorem diagonal_left (A : Sq b) (D : Sq g) (v : V (ambient cv b g)) :
    left (diagonal cv A D *ᵥ v) = A *ᵥ left v := by
  funext i
  simp [left, diagonal, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]
  rfl

theorem diagonal_right (A : Sq b) (D : Sq g) (v : V (ambient cv b g)) :
    right (diagonal cv A D *ᵥ v) = D *ᵥ right v := by
  funext i
  simp [right, diagonal, submatrix_mulVec_equiv, fromBlocks_mulVec, Function.comp_def]
  rfl

theorem diagonal_preserves {A : Sq b} {D : Sq g} (ha : Signature.Unitary b A)
    (hd : Signature.Unitary g D) :
    Signature.Unitary (ambient cv b g) (diagonal cv A D) := by
  intro v w
  rw [split_form, diagonal_left, diagonal_left, diagonal_right, diagonal_right, ha, hd,
    ← split_form]

theorem diagonal_injective {A A' : Sq b} {D D' : Sq g}
    (h : diagonal cv A D = diagonal cv A' D') : A = A' ∧ D = D' := by
  constructor
  · ext i j
    have e := congrArg (fun M ↦ M (axes cv b g (.inl i)) (axes cv b g (.inl j))) h
    simpa [diagonal] using e
  · ext i j
    have e := congrArg (fun M ↦ M (axes cv b g (.inr i)) (axes cv b g (.inr j))) h
    simpa [diagonal] using e

end BMSZ.Counting.Standard.UnitaryBlocks
