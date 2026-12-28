import CombUnipotent.Theory.SiegelTubeSupport

/-! # From the two-way part of the tube-domain calculation to the length bound -/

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

open SiegelResidual
open GoodIntegral.OscillatorChoice.Rallis

variable {R : ClassicalGroup} {L : Sections R} {M N V W : Submodule ℂ L.X}

attribute [local instance] dk_compact dk_count dk_right dk_left dk_finite dk_open dk_inv
variable {A U : ClassicalGroup} {s : Kind} {xs : DualPart} {q : Orbit.Signs}
  {F : Family A U R s xs q} {i : Cases s xs} {u : F.Coordinates i}
  {ψ : u.frame.native.large →* ℂ} (B : ScalarSection u ψ L)

variable {n : ℕ}

/-- Only the neighbours with both Sahi factors nonzero are used.
Either orientation of the induction parameter gives the same edges. -/
structure Spectrum (L : Sections R) (n : ℕ) where
  label : (Fin n → ℤ) → Submodule ℂ L.X → Prop
  classify : ∀ V, SiegelBarrier.Simple L V → ∃ x, Antitone x ∧ label x V
  lines : Fin (2*n+1) → R.native.K →* ℂ
  character : ∀ t V, label (scalar n t) V → ∀ v ∈ V, SiegelSteps.OnLine L (lines t) v
  transition : ∀ x y, Antitone x → Antitone y → ∀ i c, Edge i x y c →
    ∀ V, SiegelBarrier.Simple L V → label x V → ∃ W, SiegelBarrier.Simple L W ∧
      label y W ∧ SiegelBarrier.Coefficient L V W c ∧ SiegelBarrier.Coefficient L W V c

namespace Spectrum
variable (D : Spectrum L n)

def visible (M N : Submodule ℂ L.X) (x : Fin n → ℤ) : Prop :=
  ∃ V ≤ N, SiegelBarrier.Simple L V ∧ D.label x V ∧ ¬ V ≤ M

theorem same (hM : Subrepresentation L.τ M) (hN : Subrepresentation L.τ N)
    {x y : Fin n → ℤ} (h : Linked x y) : D.visible M N x ↔ D.visible M N y := by
  refine transfer h (P := D.visible M N) ?_
  rintro u v hu hv j c e ⟨S,hs,ht,hl,hn⟩
  obtain ⟨T,hk,ha,hf,hb⟩ := D.transition u v hu hv j c e S ht hl
  exact ⟨T,SiegelBarrier.enter e.nonzero hf hk hN hs,hk,ha,
    fun he ↦ hn (SiegelBarrier.enter e.nonzero hb ht hM he)⟩

include B in
theorem detects (h : u.frame.native.Natural ψ) : Detect L D.lines := by
  intro M N hM hN hlt
  obtain ⟨V,hv,hk,hn⟩ := SiegelBarrier.locate B h hM hN hlt
  obtain ⟨x,hx,he⟩ := D.classify V hk
  obtain ⟨r,hr,_⟩ := cells hx
  obtain ⟨W,hw,_,hs,hb⟩ := (D.same hM hN hr).mp ⟨V,hv,hk,he,hn⟩
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp (show ¬ (W : Set L.X) ⊆ M from hb)
  exact ⟨r,v,hw hv,hv',D.character r W hs v hv⟩

include B D in
theorem length (h : u.frame.native.Natural ψ) : AtMost L.τ (2*n+1) := by
  simpa only [Fintype.card_fin] using bound B D.lines (D.detects B h)

end Spectrum

end BMSZ.Theory.SiegelTube
