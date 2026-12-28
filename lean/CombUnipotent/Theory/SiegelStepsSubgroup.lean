import CombUnipotent.Theory.SiegelBarrierSharp

/-! # Compact irreducible tests after restriction to a sign kernel -/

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

/-- The whole compact group for the quaternionic row, or the
determinant-one compact subgroup for the split orthogonal targets. -/
def StableUnder (L : Sections R) (χ : R.native.K →* ℂ) (V : Submodule ℂ L.X) : Prop :=
  ∀ k : R.native.K, χ k = 1 → ∀ v ∈ V, L.τ k.val v ∈ V

structure TypeOf (L : Sections R) (χ : R.native.K →* ℂ) (V : Submodule ℂ L.X) : Prop where
  stable : StableUnder L χ V
  finite : FiniteDimensional ℂ V
  nonzero : V ≠ ⊥
  simple : ∀ W ≤ V, StableUnder L χ W → W ≠ ⊥ → V ≤ W

theorem restrict_type (hv : SiegelBarrier.Simple L V) (χ : R.native.K →* ℂ) :
    ∃ W ≤ V, TypeOf L χ W := by
  have := hv.finite
  let f (W : Submodule ℂ L.X) := finrank ℂ W
  let S := {W | W ≤ V ∧ StableUnder L χ W ∧ W ≠ ⊥}
  have ha : V ∈ S := ⟨le_rfl,fun k _ ↦ hv.stable k,hv.nonzero⟩
  obtain ⟨W,⟨hw,hs,hn⟩,hmin⟩ := (measure f).wf.has_min S ⟨V,ha⟩
  have hwf := Submodule.finiteDimensional_of_le hw
  refine ⟨W,hw,hs,hwf,hn,fun T ht ht' ht₀ ↦ ?_⟩
  by_contra h
  exact hmin T ⟨ht.trans hw,ht',ht₀⟩ (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge ht h))

include B in
theorem locate_type (h : u.frame.native.Natural ψ) (χ : R.native.K →* ℂ)
    (hM : Subrepresentation L.τ M) (hN : Subrepresentation L.τ N) (hlt : M < N) :
    ∃ W ≤ N, TypeOf L χ W ∧ ¬ W ≤ M := by
  obtain ⟨V,hv,ht,hn⟩ := locate B h hM hN hlt
  obtain ⟨W,hw,hk⟩ := restrict_type ht χ
  refine ⟨W,hw.trans hv,hk,fun he ↦ hn ?_⟩
  have hs : Stable L (V ⊓ M) :=
    fun k x hx ↦ ⟨ht.stable k x hx.1,hM.2 _ _ hx.2⟩
  have hv' : V ⊓ M ≠ ⊥ := by
    intro e
    exact hk.nonzero (le_bot_iff.mp (e ▸ (show W ≤ V ⊓ M from le_inf hw he)))
  exact (ht.simple _ inf_le_left hs hv').trans inf_le_right

theorem enter_type {c : ℤ} (hc : c ≠ 0) (e : Coefficient L V W c)
    (hw : TypeOf L χ W) (h : Subrepresentation L.τ M) (hv : V ≤ M) : W ≤ M := by
  obtain ⟨w,h₁,h₂,h₃⟩ := e
  have ha := first_le h hv h₃
  have hb : w ∈ M := by
    have : (c:ℂ) ≠ 0 := by exact_mod_cast hc
    simpa only [inv_smul_smul₀ this] using M.smul_mem (c:ℂ)⁻¹ ha
  have hs : StableUnder L χ (W ⊓ M) :=
    fun k hk x hx ↦ ⟨hw.stable k hk x hx.1,h.2 _ _ hx.2⟩
  have hn : W ⊓ M ≠ ⊥ := (W ⊓ M).ne_bot_iff.mpr ⟨w,⟨h₁,hb⟩,h₂⟩
  exact (hw.simple _ inf_le_left hs hn).trans inf_le_right

end BMSZ.Theory.SiegelSteps
