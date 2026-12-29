import CombUnipotent.CountingProof.CartanJoin
import CombUnipotent.CountingProof.NeutralCosets
import Mathlib.LinearAlgebra.Projection

/-! # The two actual parity subspaces in the dual Cartan frame
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m n d r : ℕ} {f : Family} {V : Type*}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {D : Model r f V} (A : Triple D)
  (a : Basis (Paired m 0) ℂ (badBlock A)) (b : Basis (Paired n d) ℂ (goodBlock A))

def blockSum : (badBlock A × goodBlock A) ≃ₗ[ℂ] V :=
  Submodule.prodEquivOfIsCompl _ _ (block_complement A)

def blockBasis : Basis (Paired (m+n) d) ℂ V := joinBasis a b (blockSum A)

theorem block_left (i : Paired m 0) :
    blockBasis A a b (joinIndex m n d (.inl i)) = (a i).val := by
  rw [blockBasis, join_left]
  change (a i).val + 0 = _
  exact add_zero _

theorem block_right (j : Paired n d) :
    blockBasis A a b (joinIndex m n d (.inr j)) = (b j).val := by
  rw [blockBasis, join_right]
  change 0 + (b j).val = _
  exact zero_add _

theorem block_form (ε : ℂ)
    (ha : ∀ i j, D.B (a i).val (a j).val = standardGram ε i j)
    (hb : ∀ i j, D.B (b i).val (b j).val = standardGram ε i j) :
    ∀ i j, D.B (blockBasis A a b i) (blockBasis A a b j) = standardGram ε i j := by
  intro i j
  obtain ⟨i, rfl⟩ := (joinIndex m n d).surjective i
  obtain ⟨j, rfl⟩ := (joinIndex m n d).surjective j
  rw [join_gram]
  cases i <;> cases j <;> simp only [block_left, block_right, Sum.elim_inl, Sum.elim_inr]
  · exact ha _ _
  · exact block_orthogonal A (a _).prop (b _).prop
  · exact parity_orthogonal A (q := 1-goodBit r f) (bit_lt r f) (by omega)
      (by have := bit_lt r f; omega) (b _).prop (a _).prop
  · exact hb _ _

theorem block_diagonal (x : Fin m → ℤ) (y : Fin n → ℤ)
    (hx : ∀ i, A.H.val (a i).val = (pairedWeight x i : ℂ) • (a i).val)
    (hy : ∀ i, A.H.val (b i).val = (pairedWeight y i : ℂ) • (b i).val) :
    ∀ i, A.H.val (blockBasis A a b i) =
      (pairedWeight (Fin.append x y) i : ℂ) • blockBasis A a b i := by
  intro i
  obtain ⟨i, rfl⟩ := (joinIndex m n d).surjective i
  rw [join_weight]
  cases i with
  | inl i => rw [block_left]; exact hx i
  | inr i => rw [block_right]; exact hy i

theorem frame_cosets (x : Fin m → ℤ) (y : Fin n → ℤ)
    (hx : ∀ i, A.H.val (a i).val = (pairedWeight x i : ℂ) • (a i).val)
    (hy : ∀ i, A.H.val (b i).val = (pairedWeight y i : ℂ) • (b i).val) :
    Coset (goodBit r f) x ∧ Coset (1-goodBit r f) y := by
  apply block_cosets A x y
  · intro i
    let j : Paired m 0 := .inl (.inl i)
    exact ⟨_, (a j).prop, fun h ↦ a.ne_zero j (Subtype.ext h), hx j⟩
  · intro i
    let j : Paired n d := .inl (.inl i)
    exact ⟨_, (b j).prop, fun h ↦ b.ne_zero j (Subtype.ext h), hy j⟩

end BMSZ.Counting.DualGroup
