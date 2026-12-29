import CombUnipotent.CountingProof.CartanGram
import CombUnipotent.CountingProof.CartanReindex
import CombUnipotent.CountingProof.CartanTransfer

/-! # Pairing the diagonal list in the prescribed form

Use a positive coefficient from the first half to the second
and the symmetry sign in the reverse direction. Only symmetric
forms admit the residual line.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open scoped Classical
variable {n d : ℕ}

/-- The involution exchanges the hyperbolic vectors and fixes the residual line. -/
def partner : Paired n d → Paired n d
  | .inl (.inl i) => .inl (.inr i)
  | .inl (.inr i) => .inl (.inl i)
  | .inr j => .inr j

def coefficient (ε : ℂ) : Paired n d → ℂ
  | .inl (.inr _) => ε
  | _ => 1

theorem partner_involutive : Function.Involutive (partner (n := n) (d := d)) := by
  rintro ((i | i) | i) <;> rfl

theorem pairedWeight_partner (z : Fin n → ℤ) (i : Paired n d) :
    pairedWeight z (partner i) = -pairedWeight z i := by
  rcases i with ((i | i) | i) <;> simp [pairedWeight, partner]

theorem coefficient_nonzero {ε : ℂ} (hs : ε * ε = 1) (i : Paired n d) :
    coefficient ε i ≠ 0 := by
  have hne : ε ≠ 0 := fun h ↦ by simp [h] at hs
  rcases i with ((i | i) | i) <;> simp [coefficient, hne]

theorem coefficient_partner {ε : ℂ} (hs : ε * ε = 1) (hd : d ≠ 0 → ε = 1)
    (i : Paired n d) : coefficient ε (partner i) = ε * coefficient ε i := by
  rcases i with ((i | i) | i)
  · simp [partner, coefficient]
  · simp [partner, coefficient, hs]
  · simp [partner, coefficient, hd (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))]

def standardGram (ε : ℂ) (i j : Paired n d) : ℂ :=
  if partner i = j then coefficient ε i else 0

theorem transfer_paired {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (C : BMSZ.ClassicalSpace V) (he : C.ε * C.ε = 1) (hd : d ≠ 0 → C.ε = 1)
    (H : Module.End ℂ V) (hc : ∀ x y, C.B (H x) y = - C.B x (H y))
    (b : Basis (Paired n d) ℂ V) (z : Fin n → ℤ)
    (hb : ∀ i, H (b i) = (pairedWeight z i : ℂ) • b i) :
    ∃ a : Basis (Paired n d) ℂ V,
      (∀ i, H (a i) = (pairedWeight z i : ℂ) • a i) ∧
      ∀ i j, C.B (a i) (a j) = standardGram C.ε i j := by
  let B := gramForm b partner (coefficient C.ε)
  have hr : B.Nondegenerate :=
    gramForm_regular b partner_involutive (coefficient_partner he hd) (coefficient_nonzero he)
  have hs : ∀ x y, B y x = C.ε * B x y :=
    gramForm_swap b partner_involutive (coefficient_partner he hd)
  have hz (i j : Paired n d) (h : B (b i) (b j) ≠ 0) :
      (pairedWeight z j : ℂ) = -(pairedWeight z i : ℂ) := by
    have heq : partner i = j := by
      by_contra hn
      exact h (by simp [B, gramForm_apply, hn])
    rw [← heq, pairedWeight_partner, Int.cast_neg]
  obtain ⟨a, ha, h⟩ := transfer_diagonal C H hc B hr hs b (fun i ↦ pairedWeight z i) hb hz
  refine ⟨a, ha, fun i j ↦ ?_⟩
  rw [h]
  by_cases hp : partner i = j <;> simp [B, standardGram, gramForm_apply, hp]

end BMSZ.Counting.DualGroup
