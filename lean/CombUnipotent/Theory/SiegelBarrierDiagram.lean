import CombUnipotent.Theory.SiegelBarrierFirst

/-! # A local form of the Lee–Zhu transition coefficient calculation -/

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

variable {n a : ℕ} {x y : Fin n → ℤ} {i : Fin n}

/-- Formula (4.2) at $\sigma=0$, with zero-based indices and shifted weights. -/
def rate (i : Fin n) (x y : Fin n → ℤ) : ℤ :=
  if y i = x i + 2 then i.val - x i else x i - i.val - 2

/-- Classical data on compact submodules and one Lie derivative at
a time. There is no parameter for composition length. -/
structure Spectrum (L : Sections R) (n a : ℕ) where
  label : (Fin n → ℤ) → Submodule ℂ L.X → Prop
  classify : ∀ V, Simple L V → ∃ x, Weight a x ∧ label x V
  character : ∀ r : Fin (count n a), ∃ χ : R.native.K →* ℂ,
    ∀ V, label (scalar n a r) V → ∀ v ∈ V, ∀ k : R.native.K, L.τ k.val v = χ k • v
  transition : ∀ x y, Weight a x → Weight a y → ∀ i : Fin n,
    (y i = x i + 2 ∨ x i = y i + 2) → (∀ j, j ≠ i → y j = x j) →
    ∀ V, Simple L V → label x V → ∃ W, Simple L W ∧ label y W ∧
      Coefficient L V W (rate i x y) ∧ Coefficient L W V (rate i y x)

namespace Spectrum
variable (D : Spectrum L n a)

def visible (M N : Submodule ℂ L.X) (x : Fin n → ℤ) : Prop :=
  ∃ V ≤ N, Simple L V ∧ D.label x V ∧ ¬ V ≤ M

theorem step (hM : Subrepresentation L.τ M) (hN : Subrepresentation L.τ N)
    (hx : Weight a x) (hy : Weight a y) (i : Fin n)
    (hn : y i = x i + 2 ∨ x i = y i + 2) (hj : ∀ j, j ≠ i → y j = x j)
    (hf : rate i x y ≠ 0) (hb : rate i y x ≠ 0)
    (h : D.visible M N x) : D.visible M N y := by
  obtain ⟨V,hV,hv,hl,ha⟩ := h
  obtain ⟨W,hw,hk,hu,hd⟩ := D.transition x y hx hy i hn hj V hv hl
  exact ⟨W,enter hf hu hw hN hV,hw,hk,fun he ↦ ha (enter hb hd hv hM he)⟩

theorem same (hM : Subrepresentation L.τ M) (hN : Subrepresentation L.τ N)
    (h : Linked a x y) : D.visible M N x ↔ D.visible M N y := by
  refine transfer h (P := D.visible M N) ?_
  intro u v hu hv i e
  have hf := e.free
  have hj := e.next
  have ha : rate i u v ≠ 0 := by unfold rate; split <;> omega
  have hb : rate i v u ≠ 0 := by unfold rate; split <;> omega
  exact ⟨D.step hM hN hu hv i (.inl hj) e.same ha hb,
    D.step hM hN hv hu i (.inr hj) (fun j h ↦ (e.same j h).symm) hb ha⟩

end Spectrum

end BMSZ.Theory.SiegelBarrier
