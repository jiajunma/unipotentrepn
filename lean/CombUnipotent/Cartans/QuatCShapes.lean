import CombUnipotent.Cartans.QuatAdmissible

/-! # Quaternionic symplectic signatures and actual Cartan shapes -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Orbit
variable {G : Type} [Fintype G] {u p q : ℕ}

/-- Cartans of the given signature admitting a differential of the prescribed parity. -/
@[ext] structure CShape (u : ℕ) (G : Type) [Fintype G] (p q : ℕ) where
  pairs : ℕ
  s : ℕ
  r : ℕ
  pos : 2 * (pairs+r) = p
  neg : 2 * (pairs+s) = q
  admissible : Admits false u G (Fin pairs) (Planes s r)

namespace CShape
variable (x : CShape u G p q)

def t := x.pairs-u

theorem sizes : x.pairs = u+x.t ∧ 2*x.t+(x.s+x.r) = Fintype.card G := by
  obtain ⟨z,h,h'⟩ := (admissible_iff _).mp x.admissible
  simp only [Planes,Fintype.card_sum,Fintype.card_fin] at h h'
  unfold t
  constructor <;> omega

include x in
theorem fits : 2*u ≤ p ∧ 2*u ≤ q := by
  have := x.pos
  have := x.neg
  have := x.sizes.1
  constructor <;> omega

private def code : Fin (p+1) × Fin (q+1) × Fin (p+1) := by
  have := x.pos
  have := x.neg
  exact (⟨x.pairs,by omega⟩,⟨x.s,by omega⟩,⟨x.r,by omega⟩)

instance : Finite (CShape u G p q) :=
  Finite.of_injective code fun _ _ h ↦
    CShape.ext (congrArg (fun z ↦ z.1.val) h) (congrArg (fun z ↦ z.2.1.val) h)
      (congrArg (fun z ↦ z.2.2.val) h)

theorem rank : (cSource x.t x.s x.r).rank = Fintype.card G := by
  rw [← x.sizes.2]
  have h := inducing_rank (C := .same true) (R := .absent) (x.t,(x.s,x.r),())
  exact h.trans (Nat.add_zero _)

def row : SourceIndex .Cstar (p-2*u,q-2*u) :=
  ⟨(x.t,(x.s,x.r),()),by
    have := x.sizes.1
    have := x.pos
    have := x.neg
    change (2*(x.t+x.r),2*(x.t+x.s)) = _
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

def indices (ht : p+q = 2*(2*u + Fintype.card G)) (hf : 2*u ≤ p ∧ 2*u ≤ q) :
    CShape u G p q ≃ SourceIndex .Cstar (p-2*u,q-2*u) where
  toFun := row
  invFun z := by
    obtain ⟨⟨t,⟨s,r⟩,_⟩,he⟩ := z
    change (2*(t+r),2*(t+s)) = _ at he
    rw [Prod.mk.injEq] at he
    refine ⟨u+t,s,r,by omega,by omega,(admissible_iff _).mpr ⟨t,Fintype.card_fin _,?_⟩⟩
    simp only [Planes,Fintype.card_sum,Fintype.card_fin]
    omega
  left_inv y := CShape.ext y.sizes.1.symm rfl rfl
  right_inv z := by
    obtain ⟨⟨t,⟨s,r⟩,_⟩,h⟩ := z
    exact Subtype.ext (Prod.ext (show u+t-u=t by omega) rfl)

end CShape

end BMSZ.Counting.CartanQ
