import CombUnipotent.Theory.SiegelBarrierCut

/-! # Allowed transitions toward the diagonal cut -/

noncomputable section

namespace BMSZ.Theory.SiegelBarrier
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelLength

variable {n a t : ℕ} {x y : Fin n → ℤ}

/-- One step of size two. Indexing starts at zero, so the upward
barrier of Lee–Zhu (4.3) is precisely the equality $x_i=i$. -/
structure Up (i : Fin n) (x y : Fin n → ℤ) : Prop where
  next : y i = x i + 2
  same : ∀ j, j ≠ i → y j = x j
  free : x i ≠ i.val

/-- In the opposite direction the same edge is open. -/
theorem lower_free {i : Fin n} (h : Up i x y) : y i ≠ i.val + 2 := by
  have := h.free
  rw [h.next]
  omega

def distance (t : ℕ) (x : Fin n → ℤ) := ∑ i, (x i - t).natAbs

theorem descend (hx : Weight a x) (hc : Cut t x) (ht : t % 2 = a % 2)
    (h : ∃ i, (t:ℤ) < x i) :
    ∃ y i, Weight a y ∧ Cut t y ∧ Up i y x ∧ distance t y < distance t x := by
  let I := Finset.univ.filter fun i ↦ (t:ℤ) < x i
  have hn : I.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i := I.max' hn
  have hi : (t:ℤ) < x i := (Finset.mem_filter.mp (Finset.max'_mem I hn)).2
  have hl := hc.left i hi
  have hp := hx.parity i
  let y := Function.update x i (x i - 2)
  have he : y i = x i - 2 := Function.update_self _ _ _
  have hs (j) (hj : j ≠ i) : y j = x j := Function.update_of_ne hj _ _
  have hu (j) (hj : i < j) : x j ≤ t := by
    by_contra! ht'
    exact hj.not_ge (Finset.le_max' I j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht'⟩))
  refine ⟨y,i,⟨?_,?_⟩,⟨?_,?_⟩,⟨by omega,fun j hj ↦ (hs j hj).symm,by omega⟩,?_⟩
  · intro j k hjk
    have hh := hx.order hjk
    by_cases hj : j = i
    · subst j
      rcases hjk.eq_or_lt with h'|h'
      · rw [h']
      rw [hs k h'.ne']
      have := hu k h'
      omega
    rw [hs j hj]
    by_cases hk : k = i
    · subst k; omega
    rwa [hs k hk]
  · intro j
    by_cases hj : j = i
    · subst j; omega
    rw [hs j hj,hx.parity]
  · intro j hj
    by_cases e : j = i
    · rwa [e]
    exact hc.left j ((hs j e) ▸ hj)
  · intro j hj
    by_cases e : j = i
    · subst j; omega
    exact hc.right j ((hs j e) ▸ hj)
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = i
    · subst j; omega
    rw [hs j hj]
  exact ⟨i,Finset.mem_univ _,by omega⟩


theorem ascend (hx : Weight a x) (hc : Cut t x) (ht : t % 2 = a % 2)
    (h : ∃ i, x i < t) :
    ∃ y i, Weight a y ∧ Cut t y ∧ Up i x y ∧ distance t y < distance t x := by
  let I := Finset.univ.filter fun i ↦ x i < t
  have hn : I.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let i := I.min' hn
  have hi : x i < t := (Finset.mem_filter.mp (Finset.min'_mem I hn)).2
  have hl := hc.right i hi
  have hp := hx.parity i
  let y := Function.update x i (x i + 2)
  have he : y i = x i + 2 := Function.update_self _ _ _
  have hs (j) (hj : j ≠ i) : y j = x j := Function.update_of_ne hj _ _
  have hu (j) (hj : j < i) : (t:ℤ) ≤ x j := by
    by_contra! ht'
    exact hj.not_ge (Finset.min'_le I j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht'⟩))
  refine ⟨y,i,⟨?_,?_⟩,⟨?_,?_⟩,⟨he,hs,by omega⟩,?_⟩
  · intro j k hjk
    have hh := hx.order hjk
    by_cases hk : k = i
    · subst k
      rcases hjk.eq_or_lt with h'|h'
      · rw [h']
      rw [hs j h'.ne]
      have := hu j h'
      omega
    rw [hs k hk]
    by_cases hj : j = i
    · subst j; omega
    rwa [hs j hj]
  · intro j
    by_cases hj : j = i
    · subst j; omega
    rw [hs j hj,hx.parity]
  · intro j hj
    by_cases e : j = i
    · subst j; omega
    exact hc.left j ((hs j e) ▸ hj)
  · intro j hj
    by_cases e : j = i
    · rwa [e]
    exact hc.right j ((hs j e) ▸ hj)
  apply Finset.sum_lt_sum
  · intro j _
    by_cases hj : j = i
    · subst j; omega
    rw [hs j hj]
  exact ⟨i,Finset.mem_univ _,by omega⟩

end BMSZ.Theory.SiegelBarrier
