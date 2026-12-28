import CombUnipotent.Theory.SiegelLengthExact

/-! # Length comparison along a continuous bijection -/

noncomputable section

namespace BMSZ.Theory.SiegelLength
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelResidual
variable {G X Y Z : Type}
  [AddCommGroup X] [Module ℂ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
  [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
  {π : G → X →L[ℂ] X} {τ : G → Y →L[ℂ] Y} {ρ : G → Z →L[ℂ] Z}
  {M N : Submodule ℂ X}
  {p : X →L[ℂ] Y} {i : Z →L[ℂ] X}

theorem single (hi : ∀ g z, i (ρ g z) = π g (i z)) (hb : Function.Bijective i)
    {b : ℕ} (hr : AtMost ρ b) : AtMost π b := by
  intro n hn
  refine hr n ?_
  have h (M : Submodule ℂ X) (m : ℕ) (hs : Chain π ⊥ M m) :
      Chain ρ ⊥ (M.comap i.toLinearMap) m := by
    induction hs with
    | start hM =>
      have h₂ := preimage hi hM
      have e : (⊥ : Submodule ℂ X).comap i.toLinearMap = ⊥ :=
        (LinearMap.ker_eq_bot (f := i.toLinearMap)).mpr hb.1
      rw [e] at h₂ ⊢
      exact .start h₂
    | step _ hlt hN ih =>
      refine ih.step ⟨Submodule.comap_mono hlt.le,?_⟩ (preimage hi hN)
      intro h'
      apply hlt.not_ge
      intro x hx
      obtain ⟨z,rfl⟩ := hb.2 x
      exact h' (x := z) hx
  simpa only [Submodule.comap_top] using h ⊤ n hn

end BMSZ.Theory.SiegelLength
