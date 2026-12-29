import CombUnipotent.Howe.FirstMaps

/-!
# Generation from a lowest vector in every output grade

Vanishing below the lowest degree and cyclicity in that degree give
the base of strong induction. In the inductive step extend the map by
the compact retraction and use the full opposite differential, which
preserves the closed cyclic space modulo earlier degrees.
-/

noncomputable section
namespace BMSZ.Howe.Lowest
open Module

variable {E M K L : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  [Group K] [Group L] [AddCommGroup M] [Module ℂ M] [TopologicalSpace M]
  [IsTopologicalAddGroup M] {P : Split E} {H : ClassicalSpace E}
  {G : Set (End ℂ E)} {s : P.Symmetry H G}
  {d : ℕ} {D : ℕ → Submodule ℂ M} {Y : ∀ n, P.Grade n ≃ₗ[ℂ] D n}
  {Z W : Submodule ℂ M} (J : Lowest (D d) Z)
  {π : K →* (M →L[ℂ] M)} {σ : L →* (M →L[ℂ] M)}
  {h : ∀ n, InvariantUnder π (D n)} {j : InvariantUnder π J.space}

theorem generate (hz : InvariantUnder π Z) (hf : J.First h j)
    (a : s.Models h Y) (b : s.Corrects Y σ) (hg : QuadraticInvariants G)
    (v : J.space) (hW : IsClosed (W : Set M)) (hw : InvariantUnder σ W)
    (hi : Z ≤ W) (hv : j.Generates v J.space W) (n : ℕ) :
    j.Generates v (D n) W := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T ht hm
    let F := T.codRestrict (D n) hm
    have he : j.Maps (h n) F := ht.restrict _ hm
    change (F v).val ∈ W
    rcases lt_trichotomy n d with hn | hn | hn
    · rw [hf n hn F he]
      exact W.zero_mem
    · subst n
      have hp := (J.proj_maps (h d) hz j).comp he
      have ha : (J.proj (F v)).val ∈ W := hv _ hp.coe (fun x ↦ (J.proj (F x)).prop)
      exact (sub_add_cancel (F v).val (J.proj (F v)).val) ▸ W.add_mem (hi (J.diff (F v))) ha
    have hp := he.comp (J.proj_maps (h d) hz j)
    have hx : ((F.comp J.proj) (J.incl v)).val ∈ W := by
      refine a.propagate hW hw b hg hn (J.incl v) ?_ _ hp
      intro i hi U hu
      have hu' := hu.comp (J.incl_maps (h d) j)
      exact ih i hi _ hu'.coe (fun x ↦ (U (J.incl x)).prop)
    rwa [LinearMap.comp_apply, J.fixed] at hx

end BMSZ.Howe.Lowest
