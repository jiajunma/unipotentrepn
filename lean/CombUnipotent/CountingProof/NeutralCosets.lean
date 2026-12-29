import CombUnipotent.CountingProof.DualSummands

/-! # The cosets of the two actual blocks in (6.16)

Every nonzero neutral eigenvector has a nonzero coordinate in
some row. The residue follows from that row. Both formulas use
the original rank, including the odd rank unitary cover.
-/

noncomputable section

namespace BMSZ.Counting.DualGroup
open Module

open Roots BMSZ.Orbit
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {f : Family}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {D : Model n f V}

open Neutral
variable (A : Triple D)

theorem parity_eigenvalue {p : ℕ} (hp : p < 2) {x : V} (hx : x ≠ 0)
    (hm : x ∈ paritySum (operators A) p)
    {a : ℂ} (he : A.H.val x = a • x) :
    ∃ z : ℤ, (z : ℂ) = a ∧ z % 2 = ((1-p : ℕ) : ℤ) := by
  obtain ⟨xs, hs, hpos, hc⟩ := rows_for_triple (operators A)
  obtain ⟨u, hu, hh, hf⟩ := triple_strings (operators A) hs hc
  have hn : ∃ j, ∃ i, u x j i ≠ 0 := by
    by_contra! hz
    apply hx
    apply u.injective
    rw [map_zero]
    exact funext fun j ↦ funext fun i ↦ hz j i
  obtain ⟨j, i, hne⟩ := hn
  have hj : xs.get j % 2 = p := by
    by_contra h
    exact hne (congrFun ((parity_mem_iff (A := operators A) (u := u) ⟨hu, hf⟩
      hpos p x).mp hm j h) i)
  have hw := congrFun (congrFun (hh x) j) i
  change (rowTriple (xs.get j)).H (u x j) i = u (A.H.val x) j i at hw
  rw [he, map_smul, Pi.smul_apply, Pi.smul_apply, row_weight] at hw
  exact ⟨(xs.get j : ℤ) - 1 - 2 * i.val, smul_left_injective ℂ hne hw, by omega⟩

theorem bad_eigenvalue {x : V} (hx : x ≠ 0) (hm : x ∈ badBlock A)
    {a : ℂ} (he : A.H.val x = a • x) :
    ∃ z : ℤ, (z : ℂ) = a ∧ z % 2 = goodBit n f := by
  have hb := bit_lt n f
  obtain ⟨z, hz, hw⟩ := parity_eigenvalue A (p := 1-goodBit n f) (by omega) hx hm he
  exact ⟨z, hz, by omega⟩

theorem good_eigenvalue {x : V} (hx : x ≠ 0) (hm : x ∈ goodBlock A)
    {a : ℂ} (he : A.H.val x = a • x) :
    ∃ z : ℤ, (z : ℂ) = a ∧ z % 2 = ((1-goodBit n f : ℕ) : ℤ) :=
  parity_eigenvalue A (bit_lt n f) hx hm he

theorem block_cosets {I J : Type} (x : I → ℤ) (y : J → ℤ)
    (hb : ∀ i, ∃ v ∈ badBlock A, v ≠ 0 ∧ A.H.val v = (x i : ℂ) • v)
    (hg : ∀ j, ∃ v ∈ goodBlock A, v ≠ 0 ∧ A.H.val v = (y j : ℂ) • v) :
    Roots.Coset (goodBit n f) x ∧ Roots.Coset (1-goodBit n f) y := by
  constructor
  · intro i
    obtain ⟨v, hv, hv0, he⟩ := hb i
    obtain ⟨z, hz, hw⟩ := bad_eigenvalue A hv0 hv he
    rwa [← show z = x i by exact_mod_cast hz]
  · intro j
    obtain ⟨v, hv, hv0, he⟩ := hg j
    obtain ⟨z, hz, hw⟩ := good_eigenvalue A hv0 hv he
    rwa [← show z = y j by exact_mod_cast hz]

end BMSZ.Counting.DualGroup
