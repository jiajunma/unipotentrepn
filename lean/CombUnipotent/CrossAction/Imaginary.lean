import CombUnipotent.CrossAction.Stabilizers

/-! # The sign of imaginary roots in (4.6) as a parity character -/

noncomputable section

namespace BMSZ.Counting.CrossAction
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

variable {G R : Type} [Group G] [Fintype R]

/-- Signed action on a choice of positive imaginary roots. A simple
reflection changes the sign of precisely its own positive root. -/
structure Imaginary (G R : Type) [Group G] [Fintype R] where
  action : G →* SignedPerm R
  simple : Set G
  flips (s : G) : s ∈ simple → ∃ i, ∃ π : Perm R, action s = permute π * SignedPerm.flip i
  generates : Subgroup.closure (simple ∪ {g | ∀ i, (action g).ε i = 1}) = ⊤

namespace Imaginary

def character (D : Imaginary G R) : G →* ℂ := parity.comp D.action

theorem quadratic (D : Imaginary G R) (g : G) : D.character g * D.character g = 1 :=
  parity_sq _

def Rule (D : Imaginary G R) (χ : G →* ℂ) : Prop :=
  (∀ s ∈ D.simple, χ s = -1) ∧ (∀ g : G, (∀ i, (D.action g).ε i = 1) → χ g = 1)

theorem rule (D : Imaginary G R) : D.Rule D.character := by
  constructor
  · intro s hs
    obtain ⟨i,π,he⟩ := D.flips s hs
    simp [character,he]
  · intro g hg
    simp [character,parity_apply,hg]

theorem unique (D : Imaginary G R) {χ : G →* ℂ} (hχ : D.Rule χ) : χ = D.character := by
  ext g
  have hg : g ∈ Subgroup.closure (D.simple ∪ {g | ∀ i, (D.action g).ε i = 1}) := by
    rw [D.generates]
    exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with hx|hx
    · exact (hχ.1 x hx).trans (D.rule.1 x hx).symm
    · exact (hχ.2 x hx).trans (D.rule.2 x hx).symm
  | one => simp
  | mul x y _ _ hx hy => rw [map_mul,map_mul,hx,hy]
  | inv x _ hx =>
    have hn : D.character x ≠ 0 := by
      intro hz
      have := D.quadratic x
      simp [hz] at this
    exact mul_right_cancel₀ hn (by rw [← map_mul,← hx,← map_mul,inv_mul_cancel,map_one,map_one])

end Imaginary

end BMSZ.Counting.CrossAction
