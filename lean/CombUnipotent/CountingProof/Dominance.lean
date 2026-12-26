import CombUnipotent.CountingProof.LatticeIndex

/-! # Dominance in the sense of (3.3) and the two blocks of Lemma 6.6 -/

noncomputable section

namespace BMSZ.Counting.Roots
open Equiv SignedPerm
open scoped Classical
variable {I J : Type}

open Dynkin Sum

/-- In doubled coordinates this excludes precisely the negative integers. -/
def Allowed (d : ℤ) := d%2 = 0 → 0 ≤ d

theorem allowed_iff (d : ℤ) : Allowed d ↔ ¬∃ n : ℕ, 0 < n ∧ d = -2*n := by
  unfold Allowed
  constructor
  · rintro h ⟨n,hn,he⟩
    omega
  · intro h hd
    by_contra! hn
    exact h ⟨(-d/2).toNat,by omega,by omega⟩

structure Dominant (t : Dynkin) (R : I → I → Prop) (x : I → ℤ) : Prop where
  diff : ∀ {i j}, R i j → Allowed (x i - x j)
  add : t ≠ A → ∀ {i j}, R i j → Allowed (x i + x j)
  single : axes t → ∀ i, Allowed (axis t (x i))

structure Chamber (t : Dynkin) (R : I → I → Prop) (x : I → ℤ) : Prop where
  diff : ∀ {i j}, R i j → x j ≤ x i
  add : t ≠ A → ∀ {i j}, R i j → 0 ≤ x i + x j
  single : axes t → ∀ i, 0 ≤ x i

variable {t : Dynkin} {p q : ℕ} {R : I → I → Prop} {S : J → J → Prop}
    {x : I → ℤ} {y : J → ℤ}

theorem axis_nonneg (t : Dynkin) (d : ℤ) : 0 ≤ axis t d ↔ 0 ≤ d := by
  unfold axis
  split <;> omega

theorem dominant_iff (hx : Coset p x) :
    Dominant t R x ↔ Chamber (effective t p) R x := by
  constructor
  · intro h
    constructor
    · intro i j hij
      have := h.diff hij (by have := hx i; have := hx j; omega)
      omega
    · intro ht i j hij
      exact h.add ((eff_A _ _).mp ht) hij (by have := hx i; have := hx j; omega)
    · intro ht i
      obtain ⟨ha,he⟩ := (eff_axes (hx i) t).mp ht
      exact (axis_nonneg _ _).mp (h.single ha i he)
  · intro h
    constructor
    · intro i j hij _
      exact sub_nonneg.mpr (h.diff hij)
    · intro ht i j hij _
      exact h.add ((eff_A _ _).mpr ht) hij
    · intro ht i he
      exact (axis_nonneg _ _).mpr (h.single ((eff_axes (hx i) t).mpr ⟨ht,he⟩) i)

theorem dominant_split (hx : Coset p x) (hy : Coset q y) (hne : p ≠ q) :
    Dominant t (Sum.Lex R S) (Sum.elim x y) ↔ Dominant t R x ∧ Dominant t S y := by
  constructor
  · intro h
    exact ⟨⟨fun hij ↦ h.diff (.inl hij),fun ht _ _ hij ↦ h.add ht (.inl hij),
      fun ht i ↦ h.single ht (.inl i)⟩,
      ⟨fun hij ↦ h.diff (.inr hij),fun ht _ _ hij ↦ h.add ht (.inr hij),
      fun ht j ↦ h.single ht (.inr j)⟩⟩
  · rintro ⟨hb,hg⟩
    constructor
    · intro i j hij
      cases hij with
      | inl h => exact hb.diff h
      | inr h => exact hg.diff h
      | sep i j => simp only [Allowed,Sum.elim_inl,Sum.elim_inr]; have := hx i; have := hy j; omega
    · intro ht i j hij
      cases hij with
      | inl h => exact hb.add ht h
      | inr h => exact hg.add ht h
      | sep i j => simp only [Allowed,Sum.elim_inl,Sum.elim_inr]; have := hx i; have := hy j; omega
    · rintro ht (i|j)
      · exact hb.single ht i
      · exact hg.single ht j

theorem lemma_6_6_dominant (f : Family) (n : ℕ)
    (hx : Coset (goodBit n f) x) (hy : Coset (1-goodBit n f) y) :
    Dominant (ambient f) (Sum.Lex R S) (Sum.elim x y) ↔
      Chamber (badType f) R x ∧ Chamber (goodIntegral f) S y := by
  rw [dominant_split hx hy (by omega),dominant_iff hx,dominant_iff hy,eq_6_20,eq_6_21]

end BMSZ.Counting.Roots
