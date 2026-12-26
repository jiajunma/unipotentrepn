import CombUnipotent.Specht.YoungExpansion

/-! # The regular trace on one sign weight -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm

variable {K : Type} [Fintype K] {a b : ℕ} (e : Fin a ⊕ Fin b ≃ K)

def bundleYoung (p : Nat.Partition a) (q : Nat.Partition b) :
    FDRep ℂ (Perm (Fin a) × Perm (Fin b)) := FDRep.of (outer (young p) (young q))

abbrev pairYoung (p : Nat.Partition a) (q : Nat.Partition b) :
    Representation ℂ (Perm (Fin a) × Perm (Fin b)) (bundleYoung p q).V :=
  (bundleYoung p q).ρ

theorem pair_trace (p : Nat.Partition a) (q : Nat.Partition b)
    (x : Perm (Fin a) × Perm (Fin b)) :
    (pairYoung p q).character x = (young p).character x.1 * (young q).character x.2 :=
  char_outer (young p) (young q) _ _

theorem at_identity (p : Nat.Partition a) (q : Nat.Partition b)
    (m : Colors K (Fintype.card (Fin b))) :
    atColor e (pairYoung p q) m 1 = (young p).character 1 * (young q).character 1 := by
  rw [atColor,term_eval _ _ (block_inj e) _ _ 1 (by simp),promote_char]
  simp only [Prod.snd_one,Prod.fst_one,map_one,one_perm,one_mul]
  exact pair_trace p q _

theorem sum_block_char (x : SignedPerm (Fin a) × SignedPerm (Fin b)) :
    (∑ p : Nat.Partition a, ∑ q : Nat.Partition b,
      ((young p).character 1 * (young q).character 1) *
        (promote (pairYoung p q)).character x) =
    parity x.2 * ((if x.1.π = 1 then (Nat.card (Perm (Fin a)) : ℂ) else 0) *
      (if x.2.π = 1 then (Nat.card (Perm (Fin b)) : ℂ) else 0)) := by
  rw [← regular_sum,← regular_sum,sum_mul_sum,mul_sum]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro q _
  rw [promote_char,pair_trace]
  dsimp only
  ring

theorem sum_color_off (m : Colors K (Fintype.card (Fin b))) (g : SignedPerm K)
    (hg : g.π ≠ 1) :
    (∑ p : Nat.Partition a, ∑ q : Nat.Partition b,
      ((young p).character 1 * (young q).character 1) *
        atColor e (pairYoung p q) m g) = 0 := by
  let c := permute (move e m)
  by_cases h : ∃ x, c * block e x = g*c
  · obtain ⟨x,hx⟩ := h
    have h₀ (p : Nat.Partition a) (q : Nat.Partition b) :
        atColor e (pairYoung p q) m g = (promote (pairYoung p q)).character x :=
      term_eval _ _ (block_inj e) g c x hx
    simp_rw [h₀]
    rw [sum_block_char]
    have hn : ¬ (x.1.π = 1 ∧ x.2.π = 1) := by
      rintro ⟨hl,hr⟩
      apply hg
      have hπ : (block e x).π = 1 := by
        refine Equiv.ext fun k ↦ ?_
        obtain ⟨i|j,rfl⟩ := e.surjective k <;> simp [hl,hr]
      have he := congrArg SignedPerm.π hx
      rw [mul_perm,mul_perm,hπ,mul_one] at he
      exact mul_right_cancel (show g.π*c.π = 1*c.π by rw [← he,one_mul])
    split_ifs <;> simp_all
  · have ht (p : Nat.Partition a) (q : Nat.Partition b) : atColor e (pairYoung p q) m g = 0 :=
      term_zero _ _ _ c (not_exists.mp h)
    simp [ht]

theorem sum_color (m : Colors K (Fintype.card (Fin b))) (g : SignedPerm K) :
    (∑ p : Nat.Partition a, ∑ q : Nat.Partition b,
      ((young p).character 1 * (young q).character 1) *
        atColor e (pairYoung p q) m g) =
    if g.π = 1 then (Nat.card (Perm (Fin a)) : ℂ) * Nat.card (Perm (Fin b)) * phase m.val g
    else 0 := by
  split
  next hg =>
    have h p q : atColor e (pairYoung p q) m g =
        ((young p).character 1 * (young q).character 1) * phase m.val g := by
      simpa only [one_mul,at_identity] using at_sign e (pairYoung p q) m 1 g hg
    have h₁ := regular_sum (1 : Perm (Fin a))
    have h₂ := regular_sum (1 : Perm (Fin b))
    rw [ite_eq_left rfl] at h₁ h₂
    rw [← h₁,← h₂,sum_mul_sum,sum_mul]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_mul]
    apply sum_congr rfl
    intro q _
    rw [h]
    ring
  next hg => exact sum_color_off _ _ _ hg

end BMSZ.Counting.Wreath
