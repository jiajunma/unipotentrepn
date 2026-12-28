import CombUnipotent.Theory.SiegelLengthImages

/-! # Upper length bounds pass through short exact sequences -/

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

variable (h : Images π p) (hp : ∀ g x, p (π g x) = τ g (p x))
  (hi : ∀ g z, i (ρ g z) = π g (i z))
  (hk : ∀ x, p x = 0 → ∃ z, i z = x) (hinj : Function.Injective i)
include h hp hi hk hinj

theorem split {n : ℕ} (hs : Chain π ⊥ M n) :
    ∃ b c, Chain τ ⊥ (M.map p.toLinearMap) b ∧ Chain ρ ⊥ (M.comap i.toLinearMap) c ∧
      n ≤ b+c := by
  induction hs with
  | start hM =>
    have h₁ := image h hp hM
    have h₂ := preimage hi hM
    have e : (⊥ : Submodule ℂ X).comap i.toLinearMap = ⊥ := by
      exact (LinearMap.ker_eq_bot (f := i.toLinearMap)).mpr hinj
    rw [Submodule.map_bot] at h₁ ⊢
    rw [e] at h₂ ⊢
    exact ⟨0,0,.start h₁,.start h₂,le_rfl⟩
  | step _ hlt hN ih =>
    obtain ⟨b,c,hb,hc,hn⟩ := ih
    obtain ⟨u,hu,hu',hu''⟩ := extend hb (image h hp hN) (Submodule.map_mono hlt.le)
    obtain ⟨v,hv,hv',hv''⟩ := extend hc (preimage hi hN) (Submodule.comap_mono hlt.le)
    refine ⟨u,v,hu,hv,?_⟩
    rcases strict hk hlt with h₁|h₂
    · have := hu'' h₁
      omega
    have := hv'' h₂
    omega

theorem add (hon : Function.Surjective p) {a b : ℕ} (ht : AtMost τ a) (hr : AtMost ρ b) :
    AtMost π (a+b) := by
  intro n hn
  obtain ⟨u,v,hu,hv,he⟩ := split h hp hi hk hinj hn
  rw [Submodule.map_top,LinearMap.range_eq_top.mpr hon] at hu
  rw [Submodule.comap_top] at hv
  exact he.trans (Nat.add_le_add (ht _ hu) (hr _ hv))

end BMSZ.Theory.SiegelLength
