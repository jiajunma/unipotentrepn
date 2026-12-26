import CombUnipotent.JInduction.Peak
import CombUnipotent.JInduction.Bidegree

/-! # Parity and distinctness of exponents in a signed column -/

noncomputable section

namespace BMSZ.Counting.JInduction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

variable {n d : ℕ} {s : Bool} {a : Mon (Fin n) d} {f : Forms (Fin n) d}

/-- Ordered exponents in the even or odd Vandermonde alternant. -/
def pattern (s : Bool) (p : Perm (Fin n)) (i : Fin n) := 2 * (p i).val + s.toNat

theorem pattern_injective (s : Bool) : Function.Injective (pattern (n := n) s) := by
  intro p q he
  apply Equiv.ext
  intro i
  have h := congrFun he i
  unfold pattern at h
  exact Fin.ext (by omega)

theorem pattern_weight (s : Bool) (p : Perm (Fin n)) :
    (∑ i, pattern s p i) = cost s n := by
  have hm : (∑ i, (p i).val) = stair n :=
    (Equiv.sum_comp p Fin.val).trans (Fin.sum_univ_eq_sum_range (fun i ↦ i) n)
  simp only [pattern, sum_add_distrib, ← mul_sum, hm, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul, cost]
  cases s <;> simp

abbrev altSpace (s : Bool) (n d : ℕ) :=
  characterSpace (Wreath.factor true s) (poly (Fin n) d)

theorem column_value (s : Bool) (g : SignedPerm (Fin n)) :
    Wreath.factor true s g = signC g.π * power s g := rfl

theorem permuted (hf : f ∈ altSpace s n d) (p : Perm (Fin n)) (a : Mon (Fin n) d) :
    f (pull a p) = signC p * f a := by
  have he : poly (Fin n) d (permute p) f a = Wreath.factor true s (permute p) * f a :=
    congrFun (hf (permute p)) a
  cases s <;> simpa [poly_apply, phaseAt, column_value] using he

theorem exponent_inj (hf : f ∈ altSpace s n d) (ha : f a ≠ 0) :
    Function.Injective a.val := by
  intro i j hij
  by_contra hn
  have hp : pull a (Equiv.swap i j) = a :=
    Subtype.ext (funext fun k ↦ apply_swap_eq_self (v := a.val) hij k)
  have he := permuted hf (Equiv.swap i j) a
  have hsign : signC (Equiv.swap i j) = -1 := by simp [Perm.sign_swap hn]
  rw [hp, hsign, neg_one_mul] at he
  exact (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) ha)
    (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)

theorem flip_phase (i : Fin n) (a : Mon (Fin n) d) :
    phaseAt (SignedPerm.flip i) a = (-1) ^ (a.val i) := by
  unfold phaseAt
  rw [prod_eq_single_of_mem i (mem_univ _)]
  · simp [SignedPerm.flip]
  · intro j _ hn
    simp [SignedPerm.flip, hn]

theorem exponent_mod (hf : f ∈ altSpace s n d) (ha : f a ≠ 0) (i : Fin n) :
    a.val i % 2 = s.toNat := by
  have he : phaseAt (SignedPerm.flip i) a * f a = Wreath.factor true s (SignedPerm.flip i) * f a :=
    congrFun (hf (SignedPerm.flip i)) a
  have hp := mul_right_cancel₀ ha he
  rw [flip_phase, neg_one_pow_eq_pow_mod_two, column_value,
    show (SignedPerm.flip i).π = 1 from rfl, map_one, one_mul] at hp
  rcases show a.val i % 2 = 0 ∨ a.val i % 2 = 1 by omega with h|h <;>
    cases s <;> norm_num [h] at hp <;> simp [h]

/-- A nonzero coefficient forces the lower bound. At equality its exponent
vector belongs to the free permutation orbit of the ordered pattern. -/
theorem column_support (hf : f ∈ altSpace s n d) (ha : f a ≠ 0) :
    cost s n ≤ d ∧ (d ≤ cost s n → ∃ p, a.val = pattern s p) := by
  let k := fun i ↦ a.val i / 2
  have hk (i : Fin n) : a.val i = 2 * k i + s.toNat := by
    have := exponent_mod hf ha i
    unfold k
    omega
  have hin : Function.Injective k := by
    intro i j he
    apply exponent_inj hf ha
    rw [hk i, hk j, he]
  have hc : (univ.image k).card = n := by rw [card_image_of_injective _ hin, card_univ, Fintype.card_fin]
  obtain ⟨hl,hu⟩ := minimum_indices _ hc
  rw [sum_image hin.injOn] at hl hu
  have hd : d = 2 * (∑ i, k i) + (if s then n else 0) := by
    rw [← a.prop]
    simp only [hk, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    cases s <;> simp
  unfold cost
  refine ⟨by omega, fun h ↦ ?_⟩
  have hr := hu (by omega)
  let p : Fin n → Fin n := fun i ↦ ⟨k i,mem_range.mp (hr ▸ mem_image_of_mem k (mem_univ i))⟩
  have hi : Function.Injective p := fun _ _ he ↦ hin (congrArg Fin.val he)
  exact ⟨Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hi,rfl⟩),
    funext hk⟩

end BMSZ.Counting.JInduction
