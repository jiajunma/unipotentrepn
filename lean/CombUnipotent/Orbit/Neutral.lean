import CombUnipotent.Orbit.StringShift
import Mathlib.Tactic.Module

/-! # Doubled infinitesimal characters on Jordan strings, Counting (6.11) -/

noncomputable section

namespace BMSZ.Orbit.StringSpace
open LinearMap Module ClassicalSpace
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}

/-- On a string of length n+1, this is twice lambda at position i. -/
def twice (i : Fin (n+1)) : ℤ := (n : ℤ) - 2 * i.val

theorem twice_rev (i : Fin (n+1)) : twice i.rev = -twice i := by
  rw [twice,twice,Fin.val_rev]; omega

theorem twice_step (i : Fin n) : twice i.succ = twice i.castSucc - 2 := by
  simp [twice]; omega

theorem twice_parity (i : Fin (n+1)) : twice i % 2 = (n%2 : ℕ) := by
  rw [twice]; omega

def neutral (n : ℕ) : Module.End ℂ (Fin (n+1) → V) where
  toFun x i := (twice i : ℂ) • x i
  map_add' _ _ := funext fun _ ↦ smul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ smul_comm _ _ _

theorem neutral_apply (x : Fin (n+1) → V) (i) : neutral n x i = (twice i : ℂ) • x i := rfl

theorem neutral_slot (i : Fin (n+1)) (v : V) :
    neutral n (slot i v) = (twice i : ℂ) • slot i v := by
  ext j
  by_cases he : j = i <;> simp [neutral_apply,slot,he]

def factor (i : Fin n) : ℂ := ((i.val : ℂ)+1) * (n - (i.val : ℂ))

def lowering (n : ℕ) : Module.End ℂ (Fin (n+1) → V) where
  toFun x := Fin.cases 0 fun i ↦ factor i • x i.castSucc
  map_add' x y := by ext i; cases i using Fin.cases <;> simp [smul_add]
  map_smul' c x := by ext i; cases i using Fin.cases <;> simp [smul_comm c]

@[simp] theorem lowering_zero (x : Fin (n+1) → V) : lowering n x 0 = 0 := by simp [lowering]

@[simp] theorem lowering_succ (x : Fin (n+1) → V) (i : Fin n) :
    lowering n x i.succ = factor i • x i.castSucc := by simp [lowering]

theorem EF (x : Fin (n+1) → V) (i : Fin (n+1)) :
    shift n (lowering n x) i = ((i.val + 1 : ℂ) * (n - (i.val : ℂ))) • x i := by
  cases i using Fin.lastCases <;> simp [factor]

theorem FE (x : Fin (n+1) → V) (i : Fin (n+1)) :
    lowering n (shift n x) i = ((i.val : ℂ) * (n+1 - (i.val : ℂ))) • x i := by
  cases i using Fin.cases
  · simp
  · simp [factor]

theorem ef (x : Fin (n+1) → V) :
    shift n (lowering n x) - lowering n (shift n x) = neutral n x := by
  ext i
  rw [Pi.sub_apply,EF,FE,neutral_apply,← sub_smul,twice]
  push_cast
  congr 1
  ring

theorem he (x : Fin (n+1) → V) :
    neutral n (shift n x) - shift n (neutral n x) = (2:ℂ) • shift n x := by
  ext i
  cases i using Fin.lastCases
  · simp [neutral_apply]
  · simp only [Pi.sub_apply,Pi.smul_apply,cast,neutral_apply,twice_step]
    push_cast
    module

theorem hf (x : Fin (n+1) → V) :
    neutral n (lowering n x) - lowering n (neutral n x) = -(2:ℂ) • lowering n x := by
  ext i
  cases i using Fin.cases
  · simp [neutral_apply]
  · simp only [Pi.sub_apply,Pi.smul_apply,lowering_succ,neutral_apply,twice_step]
    push_cast
    module

end BMSZ.Orbit.StringSpace
