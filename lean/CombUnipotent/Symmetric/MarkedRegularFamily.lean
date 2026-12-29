import CombUnipotent.Symmetric.MarkedWeightGrowth

/-! # Regularity of every lattice translate under continuous changes of group coordinates -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked
open Topology Det

variable {n : ℕ} {x : Marked n} {u : Bool} {w : Fin n → ℤ}
  {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

/-- Regularity measured on the numbered eigenlines. The height includes
both entries and inverse entries. -/
def RegularWeight (p : G →* x.torus u) (χ : G →* ℂ) (w : Fin n → ℤ) : Prop :=
  Continuous χ ∧ EntrySmooth p χ ∧
  (∀ (c : ℝ → G), c 0 = 1 → ContinuousAt c 0 → ∀ v : Fin n → ℂ,
    (∀ i, HasDerivAt (fun t ↦ values (p (c t)) i) (v i) 0) →
      HasDerivAt (fun t ↦ χ (c t)) (∑ i, (w i : ℂ) / 2 * v i) 0) ∧
  ∀ (g : G) (R : ℝ), EntryBound (p g) R → ‖χ g‖ ≤ R ^ (∑ i, (w i).natAbs)

theorem HasWeight.regular {χ : x.torus u →* ℂ} (h : HasWeight χ w) :
    RegularWeight (.id _) χ w :=
  ⟨h.continuous, h.smooth, fun _ h₀ hc _ hv ↦ h.curve h₀ hc hv, fun z _ ↦ h.growth z⟩

theorem Det.HasLiftWeight.regular {χ : x.detCover →* ℂ} (h : HasLiftWeight χ w) :
    RegularWeight (project x) χ w :=
  ⟨h.continuous, h.smooth, fun _ h₀ hc _ hv ↦ h.curve h₀ hc hv, fun z _ ↦ h.growth z⟩

theorem RegularWeight.comp {p : G →* x.torus u} {χ : G →* ℂ} (h : RegularWeight p χ w)
    (e : H →* G) (he : Continuous e) :
    RegularWeight (p.comp e) (χ.comp e) w := by
  refine ⟨h.1.comp he, ?_, ?_, fun g ↦ h.2.2.2 (e g)⟩
  · intro g
    obtain ⟨F, hs, hf⟩ := h.2.1 (e g)
    exact ⟨F, hs, he.continuousAt.eventually hf⟩
  · intro c h₀ hc v hv
    exact h.2.2.1 (e ∘ c) (by simp [h₀]) (he.continuousAt.comp hc) v hv

theorem Ordinary.regular (γ : x.Ordinary u w) (ν : Fin n → ℤ) :
    RegularWeight (.id _) (γ.atWeight ν) (translateWeight w ν) :=
  (γ.differential ν).regular

theorem Genuine.regular (γ : x.Genuine w) (ν : Fin n → ℤ) :
    RegularWeight (project x) (γ.atWeight ν) (translateWeight w ν) :=
  (γ.differential ν).regular

end BMSZ.Counting.Symmetric.Marked
