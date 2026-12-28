import CombUnipotent.Theory.SiegelBarrierDiagram

/-! # The scalar lines strictly detect every strict step -/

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

open SiegelResidual
open GoodIntegral.OscillatorChoice.Rallis

variable {R : ClassicalGroup} {L : Sections R} {M N V W : Submodule ℂ L.X}

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

namespace Spectrum
variable {n a : ℕ} (D : Spectrum L n a)

def support (M : Submodule ℂ L.X) : Finset (Fin (count n a)) :=
  Finset.univ.filter fun r ↦ D.visible ⊥ M (scalar n a r)

theorem mono (hle : M ≤ N) : D.support M ⊆ D.support N := by
  intro r hr
  obtain ⟨h,V,hv,hk,he,hn⟩ := Finset.mem_filter.mp hr
  exact Finset.mem_filter.mpr ⟨h,V,hv.trans hle,hk,he,hn⟩

include B in
theorem strict (h : u.frame.native.Natural ψ) (hM : Subrepresentation L.τ M)
    (hN : Subrepresentation L.τ N) (hlt : M < N) : D.support M ⊂ D.support N := by
  obtain ⟨V,hv,hk,hn⟩ := locate B h hM hN hlt
  obtain ⟨x,hx,he⟩ := D.classify V hk
  obtain ⟨r,hr,_⟩ := cells hx
  obtain ⟨W,hw,hj,hs,hb⟩ := (D.same hM hN hr).mp ⟨V,hv,hk,he,hn⟩
  refine ⟨D.mono hlt.le,fun hsub ↦ ?_⟩
  have hmem : r ∈ D.support N := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,W,hw,hj,hs,fun h' ↦ hb (h'.trans bot_le)⟩
  obtain ⟨_,T,ht,hu,hc,_⟩ := Finset.mem_filter.mp (hsub hmem)
  obtain ⟨χ,hχ⟩ := D.character r
  obtain ⟨v,hv,hv'⟩ := T.ne_bot_iff.mp hu.nonzero
  apply hb
  intro w hW
  rw [SiegelTypes.line B (hχ T hc v hv) (hχ W hs w hW) hv']
  exact M.smul_mem _ (ht hv)

include B in
theorem filtration (h : u.frame.native.Natural ψ)
    {j : ℕ} (c : Chain L.τ ⊥ M j) :
    Subrepresentation L.τ M ∧ j ≤ (D.support M).card := by
  induction c with
  | start h₀ => exact ⟨h₀,Nat.zero_le _⟩
  | step _ he hf ih =>
    exact ⟨hf,lt_of_le_of_lt ih.2 (Finset.card_lt_card (D.strict B h ih.1 hf he))⟩

include B D in
theorem length (h : u.frame.native.Natural ψ) : AtMost L.τ (count n a) := by
  intro j c
  exact (D.filtration B h c).2.trans (by
    simpa using (Finset.card_le_univ (D.support ⊤)))

end Spectrum

end BMSZ.Theory.SiegelBarrier
