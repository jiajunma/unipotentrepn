import CombUnipotent.Specht.SplitCharacters
import CombUnipotent.CountingProof.CartanB

/-! # Half-integral translation on the split component characters in Counting (4.5) and §8.2 -/

noncomputable section

namespace BMSZ.Counting.CartanB
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical

/-- A split coordinate. The good part has representative weight one half.
The second bit records evaluation of the component character at minus one. -/
@[ext] structure SplitSlot where
  half : Bool
  minus : Bool
  deriving DecidableEq

namespace SplitSlot

def weight (x : SplitSlot) : ℂ := if x.half then 1/2 else 0

def shift (z : ℂ) (x : SplitSlot) : ℤ := if x.half ∧ z = -1 then -1 else 0

def turn (z : ℂ) (x : SplitSlot) : SplitSlot :=
  ⟨x.half,if x.half ∧ z = -1 then !x.minus else x.minus⟩

/-- No imaginary root involves this coordinate, so the two δ terms vanish. -/
theorem shift_eq {z : ℂ} (hz : z*z = 1) (x : SplitSlot) :
    (shift z x : ℂ) = z*x.weight - x.weight := by
  rcases mul_self_eq_one_iff.mp hz with rfl|rfl <;>
    cases x with | mk l b => cases l <;> norm_num [weight,shift]

theorem turn_one (x : SplitSlot) : turn 1 x = x := by
  norm_num [turn]

theorem turn_mul {z w : ℂ} (hz : z*z = 1) (hw : w*w = 1) (x : SplitSlot) :
    turn (z*w) x = turn z (turn w x) := by
  rcases mul_self_eq_one_iff.mp hz with rfl|rfl <;>
    rcases mul_self_eq_one_iff.mp hw with rfl|rfl <;>
    cases x with | mk l b => cases l <;> norm_num [turn]

def value (x : SplitSlot) (u : ℤˣ) : ℂ := if x.minus then (u.val : ℂ) else 1

theorem twist (z : ℂ) (x : SplitSlot) (u : ℤˣ) :
    (turn z x).value u = x.value u * (u.val : ℂ) ^ shift z x := by
  rcases x with ⟨l,b⟩
  rcases Int.units_eq_one_or u with rfl|rfl <;> by_cases h : z = -1 <;>
    cases l <;> cases b <;> norm_num [turn,value,shift,h]

/-- The two integral colors and the single half-integral color. -/
def color (x : SplitSlot) : Option Bool := if x.half then none else some x.minus

theorem color_turn (z : ℂ) (x : SplitSlot) : (turn z x).color = x.color := by
  unfold color turn
  cases x.half <;> simp

theorem same_color {x y : SplitSlot} :
    x.color = y.color ↔ ∃ z : ℂ, z*z = 1 ∧ turn z x = y := by
  constructor
  · rintro h
    rcases x with ⟨l,b⟩
    rcases y with ⟨m,c⟩
    cases l <;> cases m <;> cases b <;> cases c <;> simp [color] at h
    all_goals first | exact ⟨1,one_mul _,turn_one _⟩ | exact ⟨-1,by simp,by simp [turn]⟩
  · rintro ⟨z,_,rfl⟩
    exact (color_turn z x).symm

end SplitSlot

abbrev Split (A : Type) := A → SplitSlot

namespace Split
variable {A : Type} (g : SignedPerm A) (x : Split A)

def act (g : SignedPerm A) (x : Split A) : Split A :=
  fun i ↦ SplitSlot.turn (g.ε (g.π.symm i)) (x (g.π.symm i))

theorem at_image (i : A) :
    act g x (g.π i) = SplitSlot.turn (g.ε i) (x i) := by simp [act]

theorem one : act 1 x = x := funext fun i ↦ SplitSlot.turn_one (x i)

theorem mul (h : SignedPerm A) : act (g*h) x = act g (act h x) := by
  funext i
  obtain ⟨j,rfl⟩ := (g*h).π.surjective i
  rw [at_image,mul_perm,Perm.mul_apply,at_image,at_image,mul_sign,
    SplitSlot.turn_mul (g.sq _) (h.sq _)]

variable [Fintype A]

def character (x : Split A) : ComponentChar A := signChar fun i ↦ (x i).minus

theorem character_apply (u : A → ℤˣ) :
    character x u = ∏ i, (x i).value (u i) := rfl

theorem equation_4_5 (u : A → ℤˣ) :
    character (act g x) u = cross g (character x) u *
      ∏ i, ((u (g.π i)).val : ℂ) ^ (x i).shift (g.ε i) := by
  rw [character_apply,← Equiv.prod_comp g.π]
  change _ = (∏ i, (x i).value (u (g.π i))) * _
  simp only [at_image,SplitSlot.twist,prod_mul_distrib]

def decode (l : A → Bool) (χ : ComponentChar A) : Split A :=
  fun i ↦ ⟨l i,(signEquiv A).symm χ i⟩

def equivalence (A : Type) [Fintype A] : Split A ≃ ((A → Bool) × ComponentChar A) where
  toFun x := (fun i ↦ (x i).half, character x)
  invFun y := decode y.1 y.2
  left_inv x := by
    funext i
    change SplitSlot.mk _ ((signEquiv A).symm (signEquiv A _) i) = _
    rw [Equiv.symm_apply_apply]
  right_inv y := Prod.ext rfl ((signEquiv A).apply_symm_apply y.2)

end Split

end BMSZ.Counting.CartanB
