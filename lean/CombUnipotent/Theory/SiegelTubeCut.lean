import CombUnipotent.Theory.SiegelStepsRows

/-! # The two adjacent barriers on a quaternionic orthogonal tube -/

noncomputable section

namespace BMSZ.Theory.SiegelTube
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

variable {n t : ℕ} {x y : Fin n → ℤ}

/-- Shift the integral compact label $m$ to $x=m+n$. The two
coefficients in Sahi (4) at the lower endpoint have this product.
The parameter may be replaced by its negative. -/
def product (i : Fin n) (x : Fin n → ℤ) :=
  (x i - 2 * i.val - 1) * (x i - 2 * i.val)

theorem formula (i : Fin n) (m : Fin n → ℤ) (t : ℤ) (ht : t = 1 ∨ t = -1) :
    let z := 2 * (m i + (n:ℤ) - 2 * (i.val+1) + 1) + 1
    (z - t) * (z + t) = 4 * product i (fun j ↦ m j + n) := by
  rcases ht with rfl|rfl <;> simp only [product] <;> ring

/-- A scalar target on the same side of every effective barrier. -/
structure Cut (t : ℕ) (x : Fin n → ℤ) : Prop where
  high : ∀ i, (t:ℤ) < x i → 2*i.val+1 < t
  low : ∀ i, x i < t → t < 2*i.val+1

theorem cut (hx : Antitone x) : ∃ t ≤ 2*n, Cut t x := by
  let f := fun p : ℕ ↦ ∀ i : Fin n, i.val = p → x i ≤ 2*(p:ℤ)+1
  have he : f n := by
    intro i hi
    omega
  have h : ∃ p, f p := ⟨n,he⟩
  let p := Nat.find h
  have hp : p ≤ n := Nat.find_min' h he
  have hl (i : Fin n) (hi : i.val < p) : 2*(p:ℤ) ≤ x i := by
    have hm : ¬ f (p-1) := Nat.find_min h (show p-1 < p by omega)
    by_contra! he
    apply hm
    intro j hj
    have hu := hx (show i ≤ j from Fin.le_iff_val_le_val.mpr (by omega))
    omega
  by_cases h₀ : ∃ i : Fin n, i.val = p ∧ x i = 2*(p:ℤ)+1
  · obtain ⟨j,hj,he'⟩ := h₀
    refine ⟨2*p+1,by omega,⟨?_,?_⟩⟩
    · intro i hi
      have : i < j := lt_of_not_ge fun h' ↦ (by have := hx h'; omega)
      omega
    intro i hi
    have : j < i := lt_of_not_ge fun h' ↦ (by have := hx h'; omega)
    omega
  refine ⟨2*p,by omega,⟨?_,?_⟩⟩
  · intro i hi
    by_contra! hge
    let j : Fin n := ⟨p,by omega⟩
    have hu : x j ≤ 2*(p:ℤ)+1 := Nat.find_spec h j rfl
    have hv := hx (show j ≤ i from show p ≤ i.val by omega)
    exact h₀ ⟨j,rfl,by omega⟩
  intro i hi
  by_contra! hge
  have h' := hl i (by omega)
  omega

def scalar (n : ℕ) (t : Fin (2*n+1)) : Fin n → ℤ := fun _ ↦ t.val

theorem index_unique (hx : Cut t x) {s : ℕ} (hy : Cut s x) (ht : t ≤ 2*n)
    (hs : s ≤ 2*n) : t = s := by
  have ordered (u v : ℕ) (hu : Cut u x) (hv : Cut v x) (hle : v ≤ 2*n) : v ≤ u := by
    by_contra! h
    let i : Fin n := ⟨u/2,by omega⟩
    have hi : i.val = u/2 := rfl
    have h₁ := hu.high i
    have h₂ := hv.low i
    omega
  exact le_antisymm (ordered s t hy hx ht) (ordered t s hx hy hs)

end BMSZ.Theory.SiegelTube
