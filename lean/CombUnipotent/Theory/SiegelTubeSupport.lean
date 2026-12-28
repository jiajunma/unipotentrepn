import CombUnipotent.Theory.SiegelTubeEdges

/-! # A length test by any finite collection of compact characters -/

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

variable {ι : Type} [Fintype ι] (χ : ι → R.native.K →* ℂ)

/-- It suffices to detect each successive quotient by one of the
characters, with a lift of that character to the larger subspace. -/
def Detect (L : Sections R) (χ : ι → R.native.K →* ℂ) : Prop :=
  ∀ M N, Subrepresentation L.τ M → Subrepresentation L.τ N → M < N →
    ∃ i, ∃ v ∈ N, v ∉ M ∧ SiegelSteps.OnLine L (χ i) v

def support (L : Sections R) (χ : ι → R.native.K →* ℂ) (M : Submodule ℂ L.X) :=
  Finset.univ.filter fun i ↦ ∃ v ∈ M, v ≠ 0 ∧ SiegelSteps.OnLine L (χ i) v

include B

theorem strict (d : Detect L χ) (hM : Subrepresentation L.τ M)
    (hN : Subrepresentation L.τ N) (hlt : M < N) :
    support L χ M ⊂ support L χ N := by
  obtain ⟨j,x,hx,h₁,h₂⟩ := d M N hM hN hlt
  constructor
  · intro l hl
    obtain ⟨hu,v,hv,h₀,hc⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨hu,v,hlt.le hv,h₀,hc⟩
  intro he
  have hx0 : x ≠ 0 := fun h ↦ h₁ (h.symm ▸ M.zero_mem)
  have hj : j ∈ support L χ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,hx0,h₂⟩
  obtain ⟨_,y,hy,hy0,ha⟩ := Finset.mem_filter.mp (he hj)
  apply h₁
  rw [SiegelTypes.line B ha h₂ hy0]
  exact M.smul_mem _ hy

theorem chain (d : Detect L χ) {r : ℕ} (h : Chain L.τ ⊥ M r) :
    Subrepresentation L.τ M ∧ r ≤ (support L χ M).card := by
  induction h with
  | start h₀ => exact ⟨h₀,Nat.zero_le _⟩
  | step _ he hf ih =>
    exact ⟨hf,lt_of_le_of_lt ih.2 (Finset.card_lt_card (strict B χ d ih.1 hf he))⟩

theorem bound (d : Detect L χ) : AtMost L.τ (Fintype.card ι) :=
  fun _ h ↦ (chain B χ d h).2.trans (Finset.card_le_univ _)

end BMSZ.Theory.SiegelTube
