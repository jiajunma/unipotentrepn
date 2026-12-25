import CombUnipotent.CountingProof.PieriWeight

/-! # The Cartan parameter range in Counting §8.2

The number of complex factors assigned to the bad part is bounded
by the number of available complex factors. The corrected range is
exactly what is needed for the two summation indices of §8.1.
-/

namespace BMSZ.Counting.CartanB
open Orbit

variable {p q b t a c d n : ℕ}

def Printed (b a c d : ℕ) : Prop :=
  c + d ≤ b ∧ (b - (c+d)) % 2 = 0 ∧ c + d ≤ a

def Range (b t a c d : ℕ) : Prop :=
  Printed b a c d ∧ b ≤ 2*t + c + d

/-- No negative t₂. Both complex multiplicities are determined. -/
theorem range_iff : Range b t a c d ↔
    c + d ≤ a ∧ ∃! z : ℕ × ℕ, 2*z.1 + c + d = b ∧ z.1 + z.2 = t := by
  unfold Range Printed
  constructor
  · intro h
    refine ⟨by omega,⟨(b-(c+d))/2,t-(b-(c+d))/2⟩,?_,?_⟩
    · dsimp only; omega
    · intro z hz
      apply Prod.ext <;> dsimp only <;> omega
  · rintro ⟨_,z,⟨_,_⟩,_⟩
    omega

theorem one_four :
    (DualOrbit [1,1,1,1] (root .B) ∧ Form [1,1,1,1] .B (3,2)) ∧
    nb [1,1,1,1] .B = 2 ∧ Fits [1,1,1,1] .B (3,2) ∧
    Printed 2 0 0 0 ∧ ¬ Range 2 0 0 0 0 := by
  unfold Range Printed
  decide +kernel

@[ext] structure Cartan (p q : ℕ) where
  t : ℕ
  a : ℕ
  pos : 2*t + a ≤ p
  neg : 2*t + a ≤ q

@[ext] structure Parameter (p q b : ℕ) extends Cartan p q where
  c : ℕ
  d : ℕ
  allowed : Range b t a c d

@[ext] structure BadIndex (b : ℕ) where
  t : ℕ
  c : ℕ
  d : ℕ
  size : 2*t + c + d = b

/-- The two remainders in Proposition 8.2 determine a B label. -/
@[ext] structure GoodIndex (p q : ℕ) where
  t : ℕ
  a : ℕ
  r : ℕ
  s : ℕ
  pos : 2*t + a + 2*r ≤ p ∧ p ≤ 2*t + a + 2*r + 1
  neg : 2*t + a + 2*s ≤ q ∧ q ≤ 2*t + a + 2*s + 1

def GoodIndex.label (u : GoodIndex p q) : RootType :=
  if 2*u.t + u.a + 2*u.r < p then .Bplus else .Bminus

theorem label_iff (u : GoodIndex p q) (hn : p + q = 2*n + 1) :
    2*u.t + u.a + u.r + u.s = n ∧
    (u.label = .Bplus ∧ p = 2*u.t + u.a + 2*u.r + 1 ∧ q = 2*u.t + u.a + 2*u.s ∨
     u.label = .Bminus ∧ p = 2*u.t + u.a + 2*u.r ∧ q = 2*u.t + u.a + 2*u.s + 1) := by
  have := u.pos
  have := u.neg
  unfold GoodIndex.label
  split <;> simp <;> omega

def compact (p q : ℕ) : Cartan p q ≃ GoodIndex p q where
  toFun x := by
    have := x.pos
    have := x.neg
    exact ⟨x.t,x.a,(p - (2*x.t+x.a))/2,(q - (2*x.t+x.a))/2,by omega,by omega⟩
  invFun u := by
    have := u.pos
    have := u.neg
    exact ⟨u.t,u.a,by omega,by omega⟩
  left_inv _ := rfl
  right_inv u := by
    have := u.pos
    have := u.neg
    exact GoodIndex.ext rfl rfl (by dsimp; omega) (by dsimp; omega)

def badPart (x : Parameter p q b) : BadIndex b where
  t := (b - (x.c+x.d))/2
  c := x.c
  d := x.d
  size := by have := x.allowed; unfold Range Printed at this; omega

def goodPart (x : Parameter p q b) : Cartan (p-b) (q-b) := by
  have hr := x.allowed
  unfold Range Printed at hr
  have := x.pos
  have := x.neg
  have := (badPart x).size
  exact ⟨x.t - (badPart x).t,x.a - (x.c+x.d),by dsimp only [badPart]; omega,
    by dsimp only [badPart]; omega⟩

theorem feasible (x : Parameter p q b) : b ≤ p ∧ b ≤ q := by
  have := x.pos
  have := x.neg
  have := x.allowed
  unfold Range Printed at this
  omega

def assemble (hp : b ≤ p) (hq : b ≤ q)
    (u : BadIndex b) (v : Cartan (p-b) (q-b)) : Parameter p q b := by
  have := u.size
  have := v.pos
  have := v.neg
  exact ⟨⟨u.t+v.t,u.c+u.d+v.a,by omega,by omega⟩,u.c,u.d,by simp only [Range,Printed]; omega⟩

/-- Splitting the cross-action index of §8.2 gives precisely the indices
of Proposition 8.1 and Proposition 8.2 for the two factors. -/
def split (hp : b ≤ p) (hq : b ≤ q) :
    Parameter p q b ≃ BadIndex b × Cartan (p-b) (q-b) where
  toFun x := (badPart x,goodPart x)
  invFun z := assemble hp hq z.1 z.2
  left_inv x := by
    have := x.allowed
    unfold Range Printed at this
    apply Parameter.ext <;> dsimp only [assemble,goodPart,badPart] <;> omega
  right_inv z := by
    rcases z with ⟨u,v⟩
    have := u.size
    apply Prod.ext
    · apply BadIndex.ext <;> dsimp only [assemble,badPart]; omega
    · apply Cartan.ext <;> dsimp only [assemble,goodPart,badPart] <;> omega

def factors (hp : b ≤ p) (hq : b ≤ q) :
    Parameter p q b ≃ BadIndex b × GoodIndex (p-b) (q-b) :=
  (split hp hq).trans (Equiv.prodCongr (Equiv.refl _) (compact _ _))

end BMSZ.Counting.CartanB
