import CombUnipotent.Cartans.Trace

/-! # Disjoint unions, tensor products and signatures in the Cartan lists -/

noncomputable section

namespace BMSZ.Counting.Cartans
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
open Analysis (Kind)
open DualPart DualPart.Weyl Orbit Symbols Wreath.Source
variable {G H V W : Type} [Group G] [Group H] [Finite G] [Finite H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

/-- Entries are indexed by the discrete parameters of the Cartans.
Rank and signature conditions may rule out most entries. -/
structure Blocks where
  K : Type
  entry : K → Option Block

namespace Blocks

abbrev places (A : Blocks) := Σ k, Fin (height (A.entry k))

def add (A B : Blocks) : Blocks :=
  ⟨A.K ⊕ B.K,Sum.elim A.entry B.entry⟩

def mul (A B : Blocks) : Blocks :=
  ⟨A.K × B.K,fun k ↦ tensor (A.entry k.1) (B.entry k.2)⟩

def atSigns (A : Blocks) (p : A.K → Prop) : Blocks :=
  ⟨Subtype p,fun k ↦ A.entry k.val⟩

def noTerms : Blocks := ⟨Empty,Empty.elim⟩

def one {T : Type} (f : T → Option Block) (w : T → ℕ) (h : ∀ k, height (f k) = w k) :
    places ⟨T,f⟩ ≃ (Σ k, Fin (w k)) :=
  Equiv.sigmaCongrRight fun k ↦ finCongr (h k)

def signed {T : Type} (p : T → Prop) (f : T → Option Block) (w : T → ℕ)
    (h : ∀ k, height (f k) = w k) :
    places (atSigns ⟨T,f⟩ p) ≃ {x : Σ k, Fin (w k) // p x.1} where
  toFun x := ⟨⟨x.1.val,finCongr (h _) x.2⟩,x.1.prop⟩
  invFun y := ⟨⟨y.val.1,y.prop⟩,(finCongr (h _)).symm y.val.2⟩
  left_inv x := by
    rcases x with ⟨⟨k,hk⟩,v⟩
    exact congrArg (Sigma.mk (β := fun j : Subtype p ↦ Fin (height (f j.val))) ⟨k,hk⟩)
      ((finCongr (h k)).symm_apply_apply v)
  right_inv y := by rcases y with ⟨⟨k,v⟩,hk⟩; simp

def sumEquiv (A B : Blocks) : places (add A B) ≃ places A ⊕ places B where
  toFun
    | ⟨.inl k,n⟩ => .inl ⟨k,n⟩
    | ⟨.inr k,n⟩ => .inr ⟨k,n⟩
  invFun
    | .inl ⟨k,n⟩ => ⟨.inl k,n⟩
    | .inr ⟨k,n⟩ => ⟨.inr k,n⟩
  left_inv x := by rcases x with ⟨k|k,n⟩ <;> rfl
  right_inv x := by rcases x with ⟨k,n⟩|⟨k,n⟩ <;> rfl

def slots (a b : Option Block) :
    Fin (height (tensor a b)) ≃ Fin (height a) × Fin (height b) :=
  (finCongr (height_tensor a b)).trans finProdFinEquiv.symm

def prodEquiv (A B : Blocks) : places (mul A B) ≃ places A × places B where
  toFun x :=
    let j := slots (A.entry x.1.1) (B.entry x.1.2) x.2
    (⟨x.1.1,j.1⟩,⟨x.1.2,j.2⟩)
  invFun y := ⟨(y.1.1,y.2.1),(slots _ _).symm (y.1.2,y.2.2)⟩
  left_inv x := by
    rcases x with ⟨⟨k,l⟩,v⟩
    exact congrArg (Sigma.mk (β := fun j ↦ Fin (height ((mul A B).entry j))) (k,l))
      ((slots (A.entry k) (B.entry l)).symm_apply_apply v)
  right_inv y := by rcases y with ⟨⟨k,v⟩,⟨l,w⟩⟩; simp

def emptyEquiv : places noTerms ≃ Empty where
  toFun x := x.1.elim
  invFun x := x.elim
  left_inv x := nomatch x.1
  right_inv x := nomatch x

end Blocks

end BMSZ.Counting.Cartans
