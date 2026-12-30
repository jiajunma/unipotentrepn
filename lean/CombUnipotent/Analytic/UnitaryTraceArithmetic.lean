import CombUnipotent.Analytic.UnitaryChainCounts

/-! # Parity of the relative trace in both block orders -/

noncomputable section

namespace BMSZ.Counting.Analytic
open BMSZ BMSZ.Orbit BMSZ.TypeA BMSZ.Counting.Analytic Finset

theorem uj_cancel_correction (S : ℤ) (x d n e : ℕ) (h : (2:ℤ) ∣ S-((x:ℤ)-(d:ℤ)*n)) :
    (2:ℤ) ∣ S - (e:ℤ)*d ↔ (2:ℤ) ∣ (x:ℤ) - ↑(d*(n+e)) := by
  rw [Nat.cast_mul, Nat.cast_add, mul_add, mul_comm (d : ℤ) (e : ℤ)]
  omega

theorem uj_cut_transfer (a b i j k n p : ℕ) (ha : a = b + k*n) (hi : i = j+n) (hp : p < 2) :
    (a%2 = (i*p)%2 ↔ b%2 = (j*p)%2) ↔ (k%2 ≠ p → n%2 = 0) := by
  subst a
  subst i
  rw [Nat.add_mul, Nat.add_mod b (k*n), Nat.mul_mod k n,
    Nat.add_mod (j*p) (n*p), Nat.mul_mod n p]
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
  have pp : p = 0 ∨ p = 1 := by omega
  rcases hk with hk | hk <;> rcases hn with hn | hn <;>
    rcases pp with pp | pp <;> rw [hk, hn, pp] <;> omega

theorem uj_divisible_signature (d : ℕ) (c : Bool) (T : ℤ) :
    2 ∣ T - (c.toNat:ℤ)*d ↔ ∃! m : ℤ, 2*m + (c.toNat:ℤ)*d = T := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, by omega, by
      intro y hy
      omega⟩
  · rintro ⟨m, hm, _⟩
    exact ⟨m, by omega⟩

theorem uj_even_difference (d l : ℕ) (s t : Bool) (hd : d%2 = 0) :
    (((d + (if s = t then 1 else 0)) / 2 : ℕ) : ℤ) - ((((d-l) + (if s = t then 1 else 0)) / 2 :
      ℕ) : ℤ) - ((((l + (if s = t then 1 else 0)) / 2 : ℕ) : ℤ) - ((((l-d) + (if s = t then 1
      else 0)) / 2 : ℕ) : ℤ)) = (if l < d ∧ l % 2 = 1 then -colourProduct s t else (0:ℤ)) := by
  unfold colourProduct
  by_cases h : s = t <;> simp only [h, if_true, if_false] <;> split_ifs <;> omega

theorem uj_mul_required (xs : DualPart) (cv : Bool) (d : ℕ) :
    (d*required cv xs)%2 = (d*(xs.sum+cv.toNat))%2 := by
  unfold required
  rw [Nat.mul_mod d ((xs.sum+cv.toNat)%2), Nat.mod_mod, ← Nat.mul_mod]

theorem uj_odd_difference (d l : ℕ) (s t : Bool) (hd : d%2 = 1) :
    (((d + (if s = t then 1 else 0)) / 2 : ℕ) : ℤ) - ((((d-l) + (if s = t then 1 else 0)) / 2 :
      ℕ) : ℤ) - ((((l + (if s = t then 1 else 0)) / 2 : ℕ) : ℤ) - ((((l-d) + (if s = t then 1
      else 0)) / 2 : ℕ) : ℤ)) = (if d < l ∧ l % 2 = 0 then colourProduct s t else (0:ℤ)) := by
  unfold colourProduct
  split_ifs <;> omega

theorem uj_pair_parity (d l : ℕ) (s t : Bool) :
    2 ∣ (if d%2 = 0 then (if l < d ∧ l % 2 = 1 then -colourProduct s t else (0:ℤ)) else (if d <
      l ∧ l % 2 = 0 then colourProduct s t else (0:ℤ))) - (((min d l : ℕ) : ℤ) - (d:ℤ)*l) := by
  have hmul : ((d:ℤ)*l)%2 = (((d:ℤ)%2)*((l:ℤ)%2))%2 := Int.mul_emod _ _ _
  have h1 : (d:ℤ)%2 = 0 ∨ (d:ℤ)%2 = 1 := by omega
  have h2 : (l:ℤ)%2 = 0 ∨ (l:ℤ)%2 = 1 := by omega
  unfold colourProduct
  rw [Int.dvd_iff_emod_eq_zero]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rw [h1,h2] at hmul <;> split_ifs <;> omega

theorem uj_parity_as_divisibility (a b : ℕ) :
    (2:ℤ) ∣ (a:ℤ) - b ↔ a%2 = b%2 := by omega

end BMSZ.Counting.Analytic
