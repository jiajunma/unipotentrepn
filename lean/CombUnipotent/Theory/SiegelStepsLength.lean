import CombUnipotent.Theory.SiegelStepsRoot

/-! # Compact characters strictly count closed invariant filtrations -/

noncomputable section

namespace BMSZ.Theory.SiegelSteps
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelResidual
open GoodIntegral.OscillatorChoice.Rallis

variable {R : ClassicalGroup} {L : Sections R} {M N V W : Submodule ℂ L.X}

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

open SiegelBarrier
variable {χ : R.native.K →* ℂ}

variable {n : ℕ} {b : Bool} {x : Fin n → ℕ}

namespace Local
variable (D : Local L χ n b)

theorem descend (hM : Subrepresentation L.τ M) (hN : Subrepresentation L.τ N)
    {x : Fin n → ℕ} (hx : Antitone x)
    (h : ∃ V ≤ N, TypeOf L χ V ∧ D.label x V ∧ ¬ V ≤ M) :
    ∃ v ∈ N, v ∉ M ∧ ∀ k : R.native.K, χ k = 1 → L.τ k.val v = v := by
  obtain ⟨S,hs,ht,ha,hn⟩ := h
  by_cases e : x = 0
  · subst x
    obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp
      (show ¬ (S : Set L.X) ⊆ M from hn)
    exact ⟨v,hs hv,hv',D.constant S ha v hv⟩
  obtain ⟨i,hi,hu,hd⟩ := decrease hx e
  obtain ⟨T,hk,he,hc,hc'⟩ := D.lower x hx i hi hu S ht ha
  have h₁ := enter_type (rates b hi).1 hc hk hN hs
  have h₂ : ¬ T ≤ M := fun h' ↦ hn (enter_type (rates b hi).2 hc' ht hM h')
  exact descend hM hN hu ⟨T,h₁,hk,he,h₂⟩
termination_by ∑ j, x j

include B D

theorem strict (h : u.frame.native.Natural ψ) (hs : ∀ k, χ k ^ 2 = 1)
    (hM : Subrepresentation L.τ M) (hN : Subrepresentation L.τ N) (hlt : M < N) :
    lines L χ M ⊂ lines L χ N := by
  obtain ⟨S,hn,hk,hm⟩ := locate_type B h χ hM hN hlt
  obtain ⟨x,hx,he⟩ := D.classify S hk
  exact strict_lines B hs hN hlt.le (D.descend hM hN hx ⟨S,hn,hk,he,hm⟩)

theorem filtration (h : u.frame.native.Natural ψ) (hs : ∀ k, χ k ^ 2 = 1)
    {j : ℕ} (c : Chain L.τ ⊥ M j) : Subrepresentation L.τ M ∧ j ≤ (lines L χ M).card := by
  induction c with
  | start h₀ => exact ⟨h₀,Nat.zero_le _⟩
  | step _ he hf ih =>
    exact ⟨hf,lt_of_le_of_lt ih.2 (Finset.card_lt_card (D.strict B h hs ih.1 hf he))⟩

theorem length (h : u.frame.native.Natural ψ) (hs : ∀ k, χ k ^ 2 = 1) :
    AtMost L.τ ({1,χ} : Finset (R.native.K →* ℂ)).card := by
  intro j c
  exact (D.filtration B h hs c).2.trans (Finset.card_filter_le _ _)

end Local

end BMSZ.Theory.SiegelSteps
