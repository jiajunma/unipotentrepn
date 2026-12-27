import CombUnipotent.Cartans.QuatAdmissible

/-! # Quaternionic orthogonal signatures and actual Cartan shapes -/

noncomputable section

namespace BMSZ.Counting.CartanQ
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open CartanB CartanSp
open scoped Classical

open Cartans Orbit
variable {G : Type} [Fintype G] {u : ℕ}

@[ext] structure DShape (u : ℕ) (G : Type) [Fintype G] where
  pairs : ℕ
  k : ℕ
  admissible : Admits true u G (Fin pairs) (Fin k)

namespace DShape
variable (x : DShape u G)

def t := x.pairs-u

theorem sizes : x.pairs = u+x.t ∧ 2*x.t+x.k = Fintype.card G := by
  obtain ⟨z,h,h'⟩ := (admissible_iff _).mp x.admissible
  simp only [Fintype.card_fin] at h h'
  unfold t
  constructor <;> omega

theorem total : 2*x.pairs+x.k = 2*u+Fintype.card G := by
  have := x.sizes
  omega

private def code : Fin (2*u+Fintype.card G+1) × Fin (2*u+Fintype.card G+1) := by
  have := x.total
  exact (⟨x.pairs,by omega⟩,⟨x.k,by omega⟩)

instance : Finite (DShape u G) :=
  Finite.of_injective code fun _ _ h ↦
    DShape.ext (congrArg (fun z ↦ z.1.val) h) (congrArg (fun z ↦ z.2.val) h)

theorem rank : (dSource x.t x.k).rank = Fintype.card G := by
  rw [← x.sizes.2]
  simp [dSource,two_mul]

def row : SourceIndex .Dstar (Fintype.card G,Fintype.card G) :=
  ⟨(x.t,x.k,()),Prod.ext x.sizes.2 x.sizes.2⟩

def indices (u : ℕ) (G : Type) [Fintype G] :
    DShape u G ≃ SourceIndex .Dstar (Fintype.card G,Fintype.card G) where
  toFun := row
  invFun z := by
    obtain ⟨⟨t,k,_⟩,he⟩ := z
    refine ⟨u+t,k,(admissible_iff _).mpr ⟨t,Fintype.card_fin _,?_⟩⟩
    rw [Fintype.card_fin]
    exact congrArg Prod.fst he
  left_inv y := DShape.ext y.sizes.1.symm rfl
  right_inv z := by
    obtain ⟨⟨t,k,_⟩,h⟩ := z
    exact Subtype.ext (Prod.ext (show u+t-u=t by omega) rfl)

end DShape

end BMSZ.Counting.CartanQ
