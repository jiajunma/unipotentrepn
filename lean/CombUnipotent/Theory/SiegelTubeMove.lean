import CombUnipotent.Theory.SiegelTubeCut

/-! # A descent preserving both Sahi barriers -/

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

/-- A unit move strictly closer to the scalar label. -/
structure Move (t : ℕ) (i : Fin n) (x y : Fin n → ℤ) : Prop where
  order : Antitone y
  same : ∀ j, j ≠ i → y j = x j
  toward : (x i = y i + 1 ∧ (t:ℤ) ≤ y i) ∨ (y i = x i + 1 ∧ y i ≤ t)

theorem move (hx : Antitone x) (he : x ≠ fun _ ↦ (t:ℤ)) : ∃ i y, Move t i x y := by
  by_cases h : ∃ i, (t:ℤ) < x i
  · let I := Finset.univ.filter fun i ↦ (t:ℤ) < x i
    obtain ⟨j,hj⟩ := h
    have hn : I.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    let i := I.max' hn
    have hi : (t:ℤ) < x i := (Finset.mem_filter.mp (Finset.max'_mem I hn)).2
    let y := Function.update x i (x i - 1)
    have hy : y i = x i - 1 := Function.update_self _ _ _
    have hs (k) (hk : k ≠ i) : y k = x k := Function.update_of_ne hk _ _
    refine ⟨i,y,?_,hs,.inl (by omega)⟩
    intro k l hkl
    have h' := hx hkl
    by_cases e : k = i
    · subst k
      rcases hkl.eq_or_lt with h₁|h₁
      · rw [h₁]
      have hu : ¬ (t:ℤ) < x l := fun hn' ↦ h₁.not_ge
        (Finset.le_max' I l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn'⟩))
      rw [hs l h₁.ne']
      omega
    rw [hs k e]
    by_cases e' : l = i
    · subst l; omega
    rwa [hs l e']
  push Not at h
  have hl : ∃ i, x i < t := by
    by_contra! hf
    exact he (funext fun i ↦ le_antisymm (h i) (hf i))
  let I := Finset.univ.filter fun i ↦ x i < t
  obtain ⟨j,hj⟩ := hl
  have hn : I.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  let i := I.min' hn
  have hi : x i < t := (Finset.mem_filter.mp (Finset.min'_mem I hn)).2
  let y := Function.update x i (x i + 1)
  have hy : y i = x i + 1 := Function.update_self _ _ _
  have hs (k) (hk : k ≠ i) : y k = x k := Function.update_of_ne hk _ _
  refine ⟨i,y,?_,hs,.inr (by omega)⟩
  intro k l hkl
  have h' := hx hkl
  by_cases e : l = i
  · subst l
    rcases hkl.eq_or_lt with h₁|h₁
    · rw [h₁]
    have hu : ¬ x k < t := fun hn' ↦ h₁.not_ge
      (Finset.min'_le I k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn'⟩))
    rw [hs k h₁.ne]
    omega
  rw [hs l e]
  by_cases e' : k = i
  · subst k; omega
  rwa [hs k e']

namespace Move
variable {i : Fin n} (m : Move t i x y)

include m

theorem preserve (hc : Cut t x) : Cut t y := by
  have := m.toward
  constructor
  · intro j hj
    by_cases e : j = i
    · subst j
      exact hc.high i (by omega)
    exact hc.high j ((m.same j e) ▸ hj)
  intro j hj
  by_cases e : j = i
  · subst j
    exact hc.low i (by omega)
  exact hc.low j ((m.same j e) ▸ hj)

theorem decrease : SiegelBarrier.distance t y < SiegelBarrier.distance t x := by
  have := m.toward
  apply Finset.sum_lt_sum
  · intro j _
    by_cases e : j = i
    · subst j; omega
    rw [m.same j e]
  exact ⟨i,Finset.mem_univ _,by omega⟩

theorem free (hc : Cut t x) :
    (y i = x i + 1 ∧ product i x ≠ 0) ∨ (x i = y i + 1 ∧ product i y ≠ 0) := by
  rcases m.toward with ⟨he,ht⟩|⟨he,ht⟩
  · have h := hc.high i (by omega)
    exact .inr ⟨he,mul_ne_zero (by omega) (by omega)⟩
  have h := hc.low i (by omega)
  exact .inl ⟨he,mul_ne_zero (by omega) (by omega)⟩

end Move

end BMSZ.Theory.SiegelTube
