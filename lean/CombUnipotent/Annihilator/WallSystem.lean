import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reflection systems with finitely many separating walls

Measure all signs relative to the same base point. Only the set of
negative tests at each single point has to be finite.
-/

noncomputable section
namespace BMSZ.Counting.Continuation.AV

open scoped Classical

/-- A wall is represented by its real defining function normalized at
a reference point. The indices need not form a finite type. -/
structure WallSystem (X I : Type*) where
  base : X
  val : I → X → ℝ
  act : I → Equiv.Perm X
  pull : I → I → I
  unit (a : I) : val a base = 1
  separate : Function.Injective val
  twice (a : I) : Function.Involutive (act a)
  neg (a : I) (x : X) : val a (act a x) = -val a x
  change (a b : I) (x : X) :
    val b x - val b (act a x) = (1 - val b (act a base)) * val a x
  regular (a b : I) : val b (act a base) ≠ 0
  transport (a b : I) (x : X) :
    val b (act a x) = val b (act a base) * val (pull a b) x
  conjugate (a b : I) : act b * act a = act a * act (pull a b)
  finite (x : X) : {a | val a x < 0}.Finite

def WallSystem.Simple {X I : Type*} (S : WallSystem X I) (a : I) : Prop :=
  ∀ b, b ≠ a → 0 < S.val b (S.act a S.base)

def WallSystem.word {X I : Type*} (S : WallSystem X I) (l : List I) : Equiv.Perm X :=
  (l.map S.act).prod

noncomputable def WallSystem.crossed {X I : Type*} (S : WallSystem X I) (x : X) : Finset I :=
  (S.finite x).toFinset

namespace WallSystem
variable {X I : Type*} (S : WallSystem X I)

theorem mem_crossed (x : X) (a : I) : a ∈ S.crossed x ↔ S.val a x < 0 :=
  Set.Finite.mem_toFinset _

theorem word_cons (a : I) (l : List I) :
    S.word (a :: l) = S.act a * S.word l := by
  simp [word]

theorem pull_twice (a : I) :
  Function.Involutive (S.pull a) := by
  intro b
  have h (x : X) :
      S.val b x =
        (S.val b (S.act a S.base) * S.val (S.pull a b) (S.act a S.base)) *
          S.val (S.pull a (S.pull a b)) x := by
    have hx := S.transport a b (S.act a x)
    rw [S.twice a x, S.transport a (S.pull a b) x, ← mul_assoc] at hx
    exact hx
  have hc := h S.base
  rw [S.unit b, S.unit (S.pull a (S.pull a b)), mul_one] at hc
  apply S.separate
  funext x
  have hx := h x
  rw [← hc, one_mul] at hx
  exact hx.symm

end WallSystem

end BMSZ.Counting.Continuation.AV
