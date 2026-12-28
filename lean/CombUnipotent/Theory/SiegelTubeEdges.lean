import CombUnipotent.Theory.SiegelTubeMove

/-! # The compact-type components at the two real parameters of absolute value one -/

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

structure Edge (i : Fin n) (x y : Fin n → ℤ) (c : ℤ) : Prop where
  same : ∀ j, j ≠ i → y j = x j
  pair : (y i = x i+1 ∧ c = product i x) ∨ (x i = y i+1 ∧ c = product i y)
  nonzero : c ≠ 0

def Linked (x y : Fin n → ℤ) :=
  Relation.EqvGen (fun u v ↦ Antitone u ∧ Antitone v ∧ ∃ i c, Edge i u v c) x y

theorem reverse {i : Fin n} {c : ℤ} (e : Edge i x y c) : Edge i y x c :=
  ⟨fun j h ↦ (e.same j h).symm,e.pair.symm,e.nonzero⟩

theorem transfer (h : Linked x y) {P : (Fin n → ℤ) → Prop}
    (f : ∀ u v, Antitone u → Antitone v → ∀ i c, Edge i u v c → P u → P v) :
    P x ↔ P y := by
  induction h with
  | rel u v e =>
    obtain ⟨hu,hv,i,c,he⟩ := e
    exact ⟨f u v hu hv i c he,f v u hv hu i c (reverse he)⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

theorem contract {x : Fin n → ℤ} (hx : Antitone x) (hc : Cut t x) :
    Linked x (fun _ ↦ (t:ℤ)) := by
  by_cases e : x = fun _ ↦ (t:ℤ)
  · rw [e]
    exact Relation.EqvGen.refl _
  obtain ⟨i,y,m⟩ := move hx e
  have h : Linked x y := by
    refine .rel _ _ ⟨hx,m.order,i,?_⟩
    rcases m.free hc with ⟨he,hne⟩|⟨he,hne⟩
    · exact ⟨_,m.same,.inl ⟨he,rfl⟩,hne⟩
    exact ⟨_,m.same,.inr ⟨he,rfl⟩,hne⟩
  exact Relation.EqvGen.trans _ y _ h (contract m.order (m.preserve hc))
termination_by SiegelBarrier.distance t x
decreasing_by exact m.decrease

theorem barrier (h : Linked x y) (j : Fin n) (a : ℤ)
    (ha : a = 2*(j.val:ℤ) ∨ a = 2*(j.val:ℤ)+1) : x j ≤ a ↔ y j ≤ a := by
  refine transfer h (P := fun z ↦ z j ≤ a) ?_
  intro u v _ _ i c e hu
  by_cases hj : j = i
  · subst j
    rcases e.pair with ⟨hv,rfl⟩|⟨hv,rfl⟩
    · have hn := e.nonzero
      simp only [product,ne_eq,mul_eq_zero,not_or] at hn
      omega
    omega
  rwa [e.same j hj]

theorem distinct {r s : Fin (2*n+1)} (hrs : r < s) :
    ¬ Linked (scalar n r) (scalar n s) := by
  intro h
  let i : Fin n := ⟨r.val/2,by omega⟩
  have hi : i.val = r.val/2 := rfl
  have hb := barrier h i r.val (by omega)
  unfold scalar at hb
  omega

theorem cells (hx : Antitone x) : ∃! r, Linked x (scalar n r) := by
  obtain ⟨t,ht,hc⟩ := cut hx
  let r : Fin (2*n+1) := ⟨t,by omega⟩
  have h : Linked x (scalar n r) := contract hx hc
  refine ⟨r,h,fun s hs ↦ ?_⟩
  rcases lt_trichotomy s r with hl|he|hl
  · exact (distinct hl (.trans _ _ _ (.symm _ _ hs) h)).elim
  · exact he
  exact (distinct hl (.trans _ _ _ (.symm _ _ h) hs)).elim

end BMSZ.Theory.SiegelTube
