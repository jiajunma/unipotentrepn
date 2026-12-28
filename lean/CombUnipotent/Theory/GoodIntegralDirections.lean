import CombUnipotent.Analysis.OpenCellCompactDirection

/-! # First derivatives of sections at the identity suffice in the principal comparison -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis.OpenCell Analysis.OpenCell.Compact Analysis.OpenCell.Closure
open MeasureTheory Filter Topology
open scoped Classical ComplexConjugate

namespace Directional

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  {ρ : G →* (E →L[ℂ] E)}

/-- One derivative at the identity, with its representing vector. -/
def InfinitesimalAction (ρ : G →* (E →L[ℂ] E)) : Prop :=
  ∀ d : ℝ → G, Direction d → ∀ x : E, ∃ y : E, ∀ L : E →L[ℂ] ℂ,
    HasDerivAt (fun t ↦ L (ρ (d t) x)) (L y) 0

theorem InfinitesimalAction.all (h : InfinitesimalAction ρ) {d : ℝ → G} (hd : Direction d)
    (x : E) : ∃ y : E, ∀ L : E →L[ℂ] ℂ, ∀ t : ℝ,
      HasDerivAt (fun s ↦ L (ρ (d s) x)) (L (ρ (d t) y)) t := by
  obtain ⟨y,hx⟩ := h d hd x
  refine ⟨y,fun L t ↦ ?_⟩
  have a : HasDerivAt (fun s ↦ L (ρ (d (t+s)) x)) (L (ρ (d t) y)) 0 := by
    simp only [hd.add,map_mul]
    exact hx (L.comp (ρ (d t)))
  rw [← sub_self t] at a
  simpa only [add_sub_cancel] using a.comp_sub_const t t

theorem InfinitesimalAction.regular (h : InfinitesimalAction ρ) {d : ℝ → G} (hd : Direction d)
    (x : E) (L : E →L[ℂ] ℂ) (n : ℕ) :
    ContDiff ℝ n (fun s ↦ L (ρ (d s) x)) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t ↦ ((h.all hd x).choose_spec L t).continuousAt
  | succ n ih =>
    obtain ⟨y,hy⟩ := h.all hd x
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun t ↦ (hy L t).differentiableAt,by simp,?_⟩
    rw [show deriv (fun s ↦ L (ρ (d s) x)) = fun s ↦ L (ρ (d s) y) from
      funext fun t ↦ (hy L t).deriv]
    exact ih y

theorem InfinitesimalAction.weak (h : InfinitesimalAction ρ) :
    WeakOn ρ {d | Direction d} := fun _ hd x L ↦ h.regular hd x L 2

end Directional

end BMSZ.Theory.GoodIntegral
