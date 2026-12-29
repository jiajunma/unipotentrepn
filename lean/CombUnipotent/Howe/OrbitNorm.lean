import CombUnipotent.Howe.OrbitControl
import CombUnipotent.Analysis.NativeSmoothChains

/-!
# A continuous norm with a bound on the group action

The kernel of a controlled seminorm is closed and invariant. A minimal
kernel is zero, since a further continuous seminorm can separate any
given nonzero vector and the family is cofinal.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis.SectionTen.InductionStep Analysis.SectionTen.Moment
open Analysis.SectionTen.InductionStep.ClassicalGroup

variable {G E : Type} [Group G] [TopologicalSpace G]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  {π : G →* (E →L[ℂ] E)}

namespace Controlled

variable (a : Controlled π)

def null : Invariant π :=
  ⟨{ carrier := {x | a.p x = 0}
     zero_mem' := map_zero a.p
     add_mem' := fun {x y} hx hy ↦ le_antisymm
       ((map_add_le_add a.p x y).trans_eq (by rw [show a.p x = 0 from hx,
         show a.p y = 0 from hy, add_zero])) (apply_nonneg a.p _)
     smul_mem' := fun c x hx ↦ by
       change a.p (c • x) = 0
       rw [map_smul_eq_mul, show a.p x = 0 from hx, mul_zero] },
    isClosed_eq a.cont continuous_const, fun g x hx ↦ le_antisymm
      ((a.bound g x).trans_eq (by rw [show a.p x = 0 from hx, mul_zero]))
      (apply_nonneg a.p _)⟩

theorem null_le {b : Controlled π} (h : b.p ≤ a.p) : a.null ≤ b.null :=
  fun x hx ↦ le_antisymm ((h x).trans_eq (show a.p x = 0 from hx)) (apply_nonneg b.p x)

end Controlled

theorem norm_of_dcc [PolynormableSpace ℂ E] [T2Space E]
    (h : WellFounded ((· < ·) : Invariant π → _ → Prop))
    (hc : ∀ p : Seminorm ℂ E, Continuous p → ∃ a : Controlled π, p ≤ a.p) :
    ∃ a : Controlled π, ∀ x, a.p x = 0 → x = 0 := by
  obtain ⟨b, _⟩ := hc 0 continuous_const
  obtain ⟨_, ⟨a, rfl⟩, hm⟩ := h.has_min (Set.range (Controlled.null (π := π)))
    ⟨_, Set.mem_range_self b⟩
  refine ⟨a, fun x hx ↦ ?_⟩
  by_contra hn
  have := separating (X := E)
  obtain ⟨L, hl⟩ := SeparatingDual.exists_ne_zero (R := ℂ) hn
  let r := (normSeminorm ℂ ℂ).comp L.toLinearMap
  have hr : Continuous r := L.continuous.norm
  obtain ⟨c, he⟩ := hc (a.p ⊔ r) (a.cont.sup hr)
  have hca : c.null ≤ a.null := c.null_le (le_sup_left.trans he)
  have e : c.null = a.null := hca.eq_or_lt.resolve_right (hm _ (Set.mem_range_self c))
  have hcx : x ∈ c.null.val := e.symm ▸ (show x ∈ a.null.val from hx)
  have hle : r ≤ c.p := le_sup_right.trans he
  exact hl (norm_eq_zero.mp (le_antisymm
    ((hle x).trans_eq (show c.p x = 0 from hcx)) (norm_nonneg _)))

variable {A : ClassicalGroup} {d : A.CoverData} {ρ : A.G →* (E →L[ℂ] E)}

theorem orbit_norm (a : CasselmanWallach d ρ) :
    ∃ p : Controlled ρ, ∀ x, p.p x = 0 → x = 0 := by
  have := a.poly
  have := a.separated
  exact norm_of_dcc a.chains.2 (controlled a.toSmoothModerate)

end BMSZ.Howe.Scale
