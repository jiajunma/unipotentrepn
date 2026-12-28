import CombUnipotent.Theory.SiegelBarrierLocate

/-! # First-order transitions in closed subrepresentations -/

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

/-- First Lie derivatives of vectors in a compact irreducible subspace,
tested against the continuous dual. Taking the complex span allows
the two noncompact root directions of the complexified Lie algebra. -/
def first (L : Sections R) (V : Submodule ℂ L.X) : Submodule ℂ L.X :=
  Submodule.span ℂ {w | ∃ v ∈ V, ∃ d : ℝ → R.G, d 0 = 1 ∧ Continuous d ∧
    ∀ f : L.X →L[ℂ] ℂ, HasDerivAt (fun t ↦ f (L.τ (d t) v)) (f w) 0}

/-- A one-step transition coefficient. -/
def Coefficient (L : Sections R) (V W : Submodule ℂ L.X) (c : ℤ) : Prop :=
  ∃ w ∈ W, w ≠ 0 ∧ (c:ℂ) • w ∈ first L V

theorem first_le (h : Subrepresentation L.τ M) (hv : V ≤ M) : first L V ≤ M := by
  have := Moment.separating_quotient h.1
  apply Submodule.span_le.mpr
  rintro w ⟨v,hv',d,_,_,hd⟩
  apply (Submodule.Quotient.mk_eq_zero M).mp
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro f
  let g := f.comp M.mkQL
  have hg : (fun t ↦ g (L.τ (d t) v)) = (fun _ ↦ 0) := by
    funext t
    exact (congrArg f ((Submodule.Quotient.mk_eq_zero M).mpr (h.2 _ _ (hv hv')))).trans
      (map_zero f)
  have ht := hd g
  rw [hg] at ht
  rw [map_zero]
  exact ht.unique (hasDerivAt_const _ _)

theorem enter {c : ℤ} (hc : c ≠ 0) (e : Coefficient L V W c)
    (hw : Simple L W) (h : Subrepresentation L.τ M) (hv : V ≤ M) : W ≤ M := by
  obtain ⟨w,h₁,h₂,h₃⟩ := e
  have ha := first_le h hv h₃
  have hb : w ∈ M := by
    have : (c:ℂ) ≠ 0 := by exact_mod_cast hc
    simpa only [inv_smul_smul₀ this] using M.smul_mem (c:ℂ)⁻¹ ha
  have hs : Stable L (W ⊓ M) :=
    fun k x hx ↦ ⟨hw.stable k x hx.1,h.2 _ _ hx.2⟩
  have hn : W ⊓ M ≠ ⊥ := (W ⊓ M).ne_bot_iff.mpr ⟨w,⟨h₁,hb⟩,h₂⟩
  exact (hw.simple _ inf_le_left hs hn).trans inf_le_right

end BMSZ.Theory.SiegelBarrier
