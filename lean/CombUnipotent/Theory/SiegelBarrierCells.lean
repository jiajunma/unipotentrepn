import CombUnipotent.Theory.SiegelBarrierMove

/-! # Each transition component contains exactly one scalar weight -/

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

def Linked (a : ℕ) (x y : Fin n → ℤ) :=
  Relation.EqvGen (fun u v ↦ Weight a u ∧ Weight a v ∧ ∃ i, Up i u v) x y

theorem transfer (h : Linked a x y) {P : (Fin n → ℤ) → Prop}
    (f : ∀ u v, Weight a u → Weight a v → ∀ i, Up i u v → (P u ↔ P v)) :
    P x ↔ P y := by
  induction h with
  | rel u v e => exact f u v e.1 e.2.1 _ e.2.2.choose_spec
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem contract {x : Fin n → ℤ} (hx : Weight a x) (hc : Cut t x) (ht : t % 2 = a % 2) :
    Linked a x (fun _ ↦ (t:ℤ)) := by
  by_cases h : ∃ i, (t:ℤ) < x i
  · obtain ⟨y,i,hy,hd,hu,hl⟩ := descend hx hc ht h
    exact Relation.EqvGen.trans _ y _ (.symm _ _ (.rel _ _ ⟨hy,hx,i,hu⟩)) (contract hy hd ht)
  by_cases h' : ∃ i, x i < t
  · obtain ⟨y,i,hy,hd,hu,hl⟩ := ascend hx hc ht h'
    exact Relation.EqvGen.trans _ y _ (.rel _ _ ⟨hx,hy,i,hu⟩) (contract hy hd ht)
  push Not at h h'
  have he : x = (fun _ ↦ (t:ℤ)) := funext fun j ↦ le_antisymm (h j) (h' j)
  rw [he]
  exact Relation.EqvGen.refl _
termination_by distance t x

/-- Testing on the diagonal detects the effective barriers. -/
theorem barrier (h : Linked a x y) (j : Fin n) (hj : j.val % 2 = a % 2) :
    x j ≤ j.val ↔ y j ≤ j.val := by
  refine transfer h (P := fun u ↦ u j ≤ j.val) ?_
  intro u v hu hv i e
  by_cases hij : j = i
  · subst j
    have := hu.parity i
    have := e.next
    have := e.free
    omega
  rw [e.same j hij]

def scalar (n a : ℕ) (r : Fin (count n a)) : Fin n → ℤ := fun _ ↦ value a r.val

theorem scalar_weight (r : Fin (count n a)) : Weight a (scalar n a r) := by
  refine ⟨fun i j _ ↦ le_rfl,fun i ↦ ?_⟩
  unfold scalar value
  omega

theorem distinct (r s : Fin (count n a)) (hrs : r < s) :
    ¬ Linked a (scalar n a r) (scalar n a s) := by
  intro h
  have hb := (endpoint n a).2
  have ht : value a r.val < n := by
    unfold value at *
    omega
  let j : Fin n := ⟨value a r.val,ht⟩
  have hq := barrier h j (by simp only [j,value]; omega)
  simp only [scalar,j,value] at hq
  omega

theorem cells (hx : Weight a x) : ∃! r, Linked a x (scalar n a r) := by
  obtain ⟨r,hr,hc⟩ := cut hx
  have h : Linked a x (scalar n a ⟨r,hr⟩) := contract hx hc (by unfold value; omega)
  refine ⟨⟨r,hr⟩,h,fun s hs ↦ ?_⟩
  rcases lt_trichotomy s ⟨r,hr⟩ with hl|he|hl
  · exact (distinct _ _ hl (.trans _ _ _ (.symm _ _ hs) h)).elim
  · exact he
  exact (distinct _ _ hl (.trans _ _ _ (.symm _ _ h) hs)).elim

end BMSZ.Theory.SiegelBarrier
