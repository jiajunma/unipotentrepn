import CombUnipotent.Cell.Spectrum

/-! # The defining representation recovers all original Jordan weights -/

namespace BMSZ.Counting.Symbols
open Equiv Finset

noncomputable section
open scoped Classical

open DualPart.Weyl Wreath Wreath.Source

variable {b : Board} {m d : ℕ → ℕ} {N r : ℕ} {P Q : Pair}

open DualPart Orbit Diagonal

variable {xs : DualPart} {p : ℕ} {z : ℤ}

variable {I J : Type} [Fintype I] [Fintype J]

def standardWeights (δ : ℕ) (x : I → ℤ) : (I ⊕ I) ⊕ Fin δ → ℤ :=
  Sum.elim (Sum.elim x (-x)) (fun _ ↦ 0)

theorem standard_freq (δ : ℕ) (x : I → ℤ) (z : ℤ) :
    freq (standardWeights δ x) z = freq x z + freq x (-z) + if z = 0 then δ else 0 := by
  unfold freq standardWeights
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,neg_eq_iff_eq_neg]
  simp [eq_comm]

def IsSpectrum (δ : ℕ) (x : I → ℤ) (μ : YoungDiagram) :=
  ∀ z, freq (standardWeights δ x) z = freq (stringWeight (μ := μ)) z

def matchWeights {x : I → ℤ} {y : J → ℤ} (h : ∀ z, freq x z = freq y z) : I ≃ J :=
  Equiv.ofFiberEquiv (f := x) (g := y) (fun z ↦ Fintype.equivOfCardEq
    (by rw [← freq_eq,← freq_eq,h]))

theorem matched {x : I → ℤ} {y : J → ℤ} (h : ∀ z, freq x z = freq y z) (i : I) :
    y (matchWeights h i) = x i := Equiv.ofFiberEquiv_map _ i

variable {δ : ℕ} {x : I → ℤ} {μ : YoungDiagram}

def IsSpectrum.basis (h : IsSpectrum δ x μ) : ((I ⊕ I) ⊕ Fin δ) ≃ ↥μ.cells :=
  matchWeights h

theorem IsSpectrum.on_basis (h : IsSpectrum δ x μ) (i) :
    stringWeight (h.basis i) = standardWeights δ x i := matched h i

theorem IsSpectrum.rank (h : IsSpectrum δ x μ) :
    2*Fintype.card I + δ = μ.card := by
  have := Fintype.card_congr h.basis
  rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at this
  rw [two_mul]
  exact this

theorem freq_negative (b : Board) (m : ℕ → ℕ) (p t : ℕ) (hz : z < 0) :
    freq (coords b m p t) z = 0 :=
  freq_absent _ _ _ hz.ne (fun j ↦ hz.trans (value_pos p j) |>.ne)

theorem isSpectrum (b : Board) (hs : xs.SortedGE) (hp : ∀ x ∈ xs, x%2 = p)
    (hl : p < 2) (hx : ∀ x ∈ xs, 0 < x)
    (hk : b.k + b.k + δ = if p = 0 then 0 else xs.length) :
    IsSpectrum δ (coords b (factors xs) p (halves xs 0)) (diagram xs hs) := by
  intro z
  rw [standard_freq]
  rcases lt_trichotomy z 0 with hz|rfl|hz
  · rw [freq_negative _ _ _ _ hz,freq_cartan b hs hp hl (neg_pos.mpr hz),
      ite_eq_right hz.ne,zero_add,add_zero,freq_strings hs hp,freq_strings hs hp,
      Int.natAbs_neg,show -z % 2 = z % 2 by omega]
  · rw [neg_zero,freq_origin,ite_eq_left rfl,hk,freq_strings hs hp,Int.natAbs_zero,width_first hx]
    split_ifs <;> omega
  · rw [freq_negative _ _ _ _ (neg_neg_of_pos hz),freq_cartan b hs hp hl hz,
      ite_eq_right hz.ne',add_zero,add_zero]

def extra (γ : RootType) : ℕ := if γ = .C then 1 else 0

theorem good_spectrum {γ : RootType} (h : OrbitInput xs γ) :
    IsSpectrum (extra γ)
      (coords (goodBoard xs γ) (factors xs) (oddRows γ).toNat (halves xs 0))
      (diagram xs h.sorted) := by
  apply isSpectrum _ _ h.row_mod (by cases γ <;> decide) h.positive
  have := h.length_C
  have := h.length_D
  cases γ <;> simp [extra,goodBoard,oddRows] at * <;> omega

open Analysis (Kind)

theorem bad_spectrum {s : Kind} (hp : ∀ x ∈ xs, 0 < x) (h : Bad.Valid xs s) :
    IsSpectrum 0
      (coords (badBoard xs s) (factors (doubleRows xs)) (Bad.odd s).toNat (halves (doubleRows xs) 0))
      (diagram (doubleRows xs) (glRaw_sorted [] xs)) := by
  have hd (x : ℕ) (hx : x ∈ doubleRows xs) : x ∈ xs := by
    simpa using (glRaw_perm [] xs).mem_iff.mp hx
  apply isSpectrum _ _ (fun x hx ↦ h _ (hd _ hx)) (by cases Bad.odd s <;> decide)
    (fun x hx ↦ hp _ (hd _ hx))
  have he : (doubleRows xs).length = xs.length + xs.length := by
    rw [doubleRows,(glRaw_perm _ _).length_eq]
    simp
  cases ho : Bad.odd s <;> simp [badBoard,ho,he]

end

end BMSZ.Counting.Symbols
