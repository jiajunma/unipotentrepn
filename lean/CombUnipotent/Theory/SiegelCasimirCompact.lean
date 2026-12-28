import CombUnipotent.Theory.SiegelStepsRows

/-! # Images of compact types under component projections -/

noncomputable section

namespace BMSZ.Theory.SiegelCasimir
open BMSZ.Theory Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open ClassicalGroup Analysis.OpenCell Analysis.OpenCell.Compact
open scoped Classical ComplexConjugate
open Module
open Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Family Family.SiegelFactors QuotientDual StarExact
open MeasureTheory
open scoped SchwartzMap

open SiegelBarrier SiegelSteps
variable {n : ℕ} {b : Bool} {x y : Fin n → ℕ} {i : Fin n}

variable {R : ClassicalGroup} {L : Sections R} {χ : R.native.K →* ℂ}
  {V W U : Submodule ℂ L.X} {f g : Module.End ℂ L.X}

/-- Intertwining the kernel of the component character. -/
def Equivariant (L : Sections R) (χ : R.native.K →* ℂ) (f : Module.End ℂ L.X) : Prop :=
  ∀ k : R.native.K, χ k = 1 → ∀ v, f (L.τ k.val v) = L.τ k.val (f v)

theorem Equivariant.comp (hf : Equivariant L χ f) (hg : Equivariant L χ g) :
    Equivariant L χ (f.comp g) := by
  intro k hk v
  simp only [LinearMap.comp_apply,hf k hk,hg k hk]

theorem image (hv : TypeOf L χ V) (hf : Equivariant L χ f) (h : V.map f ≠ ⊥) :
    TypeOf L χ (V.map f) := by
  have := hv.finite
  refine ⟨?_,Module.Finite.map _ _,h,?_⟩
  · rintro k hk _ ⟨x,hx,rfl⟩
    exact ⟨_,hv.stable k hk _ hx,hf k hk x⟩
  intro W hw hs hn
  have ht : StableUnder L χ (V ⊓ W.comap f) := by
    intro k hk x hx
    exact ⟨hv.stable k hk _ hx.1,Submodule.mem_comap.mpr (by
      rw [hf k hk x]
      exact hs k hk _ hx.2)⟩
  have he : V ⊓ W.comap f ≠ ⊥ := by
    obtain ⟨w,h₁,h₂⟩ := W.ne_bot_iff.mp hn
    obtain ⟨v,hv',rfl⟩ := hw h₁
    exact (V ⊓ W.comap f).ne_bot_iff.mpr ⟨v,⟨hv',h₁⟩,fun h' ↦ h₂ (by rw [h',map_zero])⟩
  exact Submodule.map_le_iff_le_comap.mpr ((hv.simple _ inf_le_left ht he).trans inf_le_right)

end BMSZ.Theory.SiegelCasimir
