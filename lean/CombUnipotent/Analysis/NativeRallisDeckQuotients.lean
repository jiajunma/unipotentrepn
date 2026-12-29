import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-! # Open projections and comparison on quotient representatives -/

namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
open Filter Topology
open scoped Classical

theorem section_open {E : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    {F : Type} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    (p : E →L[ℂ] F) (s : F →L[ℂ] E)
    (hs : ∀ y, p (s y) = y) :
    IsOpenMap p := by
  apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
  have h : Filter.map s (𝓝 (0 : F)) ≤ 𝓝 (0 : E) := by
    simpa [Filter.Tendsto] using (s.continuous.tendsto (0 : F))
  have hmap : Filter.map p (Filter.map s (𝓝 (0 : F))) ≤
      Filter.map p (𝓝 (0 : E)) := Filter.map_mono h
  rw [Filter.map_map] at hmap
  have hps : (p ∘ s : F → F) = id := by
    funext y
    exact hs y
  rw [hps, Filter.map_id] at hmap
  exact hmap

theorem quotient_inverse {E F U V : Type}
    (p : E → U) (q : F → V) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (L : E → F) (R : F → E) (f : U → V) (g : V → U)
    (hf : ∀ x, f (p x) = q (L x)) (hg : ∀ y, g (q y) = p (R y))
    (hL : ∀ x, p (R (L x)) = p x) (hR : ∀ y, q (L (R y)) = q y) :
    Function.LeftInverse g f ∧ Function.RightInverse g f := by
  constructor
  · intro u
    obtain ⟨x, rfl⟩ := hp u
    rw [hf, hg, hL]
  · intro v
    obtain ⟨y, rfl⟩ := hq v
    rw [hg, hf, hR]

theorem quotient_intertwines {E F U V : Type}
    (p : E → U) (q : F → V) (hp : Function.Surjective p)
    (L : E → F) (f : U → V)
    (hf : ∀ x, f (p x) = q (L x))
    (A : E → E) (B : F → F) (C : U → U) (D : V → V)
    (hC : ∀ x, C (p x) = p (A x)) (hD : ∀ y, D (q y) = q (B y))
    (h : ∀ x, L (A x) = B (L x)) :
    ∀ u, f (C u) = D (f u) := by
  intro u
  obtain ⟨x, rfl⟩ := hp u
  calc
    f (C (p x)) = f (p (A x)) := by rw [hC x]
    _ = q (L (A x)) := hf (A x)
    _ = q (B (L x)) := by rw [h x]
    _ = D (q (L x)) := (hD (L x)).symm
    _ = D (f (p x)) := by rw [hf x]

theorem quotient_value {E F U V : Type}
    {R S : Type} (p : E → U) (q : F → V)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (f : U → R) (g : V → S) (L : E → R) (M : F → S)
    (hf : ∀ x, f (p x) = L x) (hg : ∀ y, g (q y) = M y)
    (A : U → V → ℂ) (B : R → S → ℂ)
    (h : ∀ x y, A (p x) (q y) = B (L x) (M y)) :
    ∀ u v, A u v = B (f u) (g v) := by
  intro u v
  obtain ⟨x, rfl⟩ := hp u
  obtain ⟨y, rfl⟩ := hq v
  rw [hf x, hg y]
  exact h x y

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange.Deck
