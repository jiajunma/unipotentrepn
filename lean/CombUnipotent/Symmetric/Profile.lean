import CombUnipotent.Symmetric.Step

/-! # The two extension lengths and the paired letters in Propositions 7.1 and 7.3 -/

noncomputable section

namespace BMSZ.Counting.Symmetric
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {a b n m z : ℕ} {P Q R : YoungDiagram}

structure Profile (n : ℕ) where
  t : ℕ
  c : ℕ
  bound : 2*t+c ≤ n

namespace Profile
variable (x : Profile n)

def mid := 2*x.t+x.c
def d := n - x.mid
def signature : Orbit.Signs := (x.t+x.d,x.t+x.c)

theorem total : 2*x.t + x.c + x.d = n := Nat.add_sub_of_le x.bound

theorem sig_total : x.signature.1 + x.signature.2 = n := by
  have := x.total
  unfold signature
  dsimp
  omega

def code (x : Profile n) : Fin (n+1) × Fin (n+1) :=
  (⟨x.t,by have := x.bound; omega⟩,⟨x.c,by have := x.bound; omega⟩)

instance : Finite (Profile n) := by
  apply Finite.of_injective code
  rintro ⟨t,c,_⟩ ⟨t',c',_⟩ he
  simp [code] at he
  obtain ⟨rfl,rfl⟩ := he
  rfl

def first : Fin (2*x.t) ⊕ Fin x.c ≃ Fin x.mid := finSumFinEquiv
def second : Fin x.mid ⊕ Fin x.d ≃ Fin n := finSumFinEquiv.trans (finCongr x.total)

/-- For real general linear groups take the sign on each pair and
trivial characters on the remaining letters. The unitary good
factor has the opposite choices on all three blocks. -/
def inducer (unitary : Bool) : Inducer n :=
  (((Inducer.core x.t (!unitary)).add unitary x.first).add unitary x.second)

end Profile

def weight (unitary : Bool) (P : YoungDiagram) (T : Matching.Pair) : ℕ :=
  if unitary then Matching.unitaryWeight P T else Matching.realWeight P T

theorem factor (unitary : Bool) (P : YoungDiagram) (T : Matching.Pair) :
    weight unitary P T = Matching.coreDim (!unitary) T.1 *
      strip unitary T.1 T.2 * strip unitary T.2 P := by cases unitary <;> rfl

theorem profile_mult (unitary : Bool) (p : Nat.Partition n) (x : Profile n) :
    (x.inducer unitary).mult p =
      ∑ u : Nat.Partition (2*x.t), ∑ v : Nat.Partition x.mid,
        weight unitary (partitionDiagram p) (partitionDiagram u,partitionDiagram v) := by
  rw [Profile.inducer,Inducer.step]
  simp only [Inducer.step,Inducer.core_mult,sum_mul,factor]
  exact sum_comm

end BMSZ.Counting.Symmetric
