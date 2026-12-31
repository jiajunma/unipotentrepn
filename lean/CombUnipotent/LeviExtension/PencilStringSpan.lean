import CombUnipotent.LeviExtension.PencilStringLeft
import CombUnipotent.LeviExtension.PencilChainDeformation

/-! # Deformation invariance propagates membership down all slots -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ BMSZ.Orbit BMSZ.Orbit.StringSpace
open BMSZ.ClassicalSpace.PolarOrbit.Graded
open scoped Classical

variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (i : Fin n) (z : ℂ) (H : Submodule ℂ (Fin (n+1) → V))

/-- Deformation invariance propagates membership down all slots. -/
theorem pencil_string_span (i : Fin n) (z : ℂ) (H : Submodule ℂ (Fin (n+1) → V)) (hs : ∀ x ∈ H, pencilChainDeformation i z x ∈ H) (ht : ∀ v : V, slot (Fin.last n) v ∈ H) : ∀ j : Fin (n+1), ∀ v : V, slot j v ∈ H := by
  have hQ : ∀ j : Fin (n + 1), ∀ l : Fin (n + 1), j ≤ l → ∀ v : V, slot l v ∈ H := by
    refine Fin.reverseInduction (motive := fun j : Fin (n + 1) =>
      ∀ l : Fin (n + 1), j ≤ l → ∀ v : V, slot l v ∈ H) ?_ ?_
    · intro l hl v
      have hlval : n ≤ l.val := hl
      have hlval' : l.val ≤ n := Nat.le_of_lt_succ l.isLt
      have hln : l.val = n := Nat.le_antisymm hlval' hlval
      have hle : l = Fin.last n := by
        apply Fin.ext
        simpa using hln
      subst l
      exact ht v
    · intro j ih
      have htarget : ∀ v : V, slot j.castSucc v ∈ H :=
        pencil_string_left i z H hs j ih
      intro l hl v
      by_cases heq : l = j.castSucc
      · subst l
        exact htarget v
      · apply ih l ?_ v
        change j.val + 1 ≤ l.val
        have hlval : j.val ≤ l.val := hl
        have hvalne : l.val ≠ j.val := by
          intro hval
          apply heq
          apply Fin.ext
          exact hval
        omega
  intro j v
  exact hQ j j le_rfl v

end BMSZ.Theory.LeviExtension.Effective
