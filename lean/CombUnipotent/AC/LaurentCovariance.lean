import CombUnipotent.AC.LaurentEquiv

/-! # Degree-preserving covariance for diagonal relations -/

noncomputable section
namespace BMSZ.AC.Relative
open Module Compact Graph
open scoped Classical

variable {I G k U V : Type} [CommRing k]
  [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
open Filtered
variable {F : Levels k U} {J : Levels k V}

variable (a : G → Operator F 0) (X : I → Operator F 1)

/-- Checking covariance on each generating operator suffices. -/
theorem stable_first {c : G → End k U} {D : I → End k U}
    (hc : ∀ g i u, c g (D i u) ∈ (first D).range) :
    Stable c (first D).range := by
  rintro g _ ⟨w,rfl⟩
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add _ _ hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | single i u => rw [first_single]; exact hc _ _ _

theorem lift_cov [Fintype I] (h : ∀ g i, ∃ c : I → k,
    ∀ x, (a g).op ((X i).op x) = ∑ j, c j • (X j).op ((a g).op x)) :
    Stable (fun g ↦ (a g).lift) (first fun i ↦ (X i).lift).range := by
  apply stable_first
  intro g i u
  obtain ⟨c,hc⟩ := h g i
  have he : (a g).lift ((X i).lift u) = ∑ j, c j • (X j).lift ((a g).lift u) := by
    apply Subtype.ext
    funext n
    rw [Submodule.coe_sum,Finset.sum_apply]
    change (a g).op ((X i).op (u.val (n-0-1))) =
      ∑ j, c j • (X j).op ((a g).op (u.val (n-1-0)))
    simp only [sub_zero,hc]
  rw [he]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ⟨_,first_single _ j _⟩

end BMSZ.AC.Relative
