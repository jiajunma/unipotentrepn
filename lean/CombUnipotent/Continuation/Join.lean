import CombUnipotent.Continuation.Prop616

/-! # Restricting the evaluation map of (6.26) to specified packets -/

noncomputable section

namespace BMSZ.Counting.Continuation
open Equiv Representation Module Finset Wreath SignedPerm OAI.Saxl
open scoped Classical TensorProduct

open JInduction
variable {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]

/-- The coherent inclusion of Proposition 6.14, restricted to the
product of the two weight stabilizers. The three irreducible bases
may contain more than the unipotent packets of interest. -/
structure WallProduct where
  Wb : Type
  Wg : Type
  [badGroup : Group Wb]
  [goodGroup : Group Wg]
  [fb : Finite Wb]
  [fg : Finite Wg]
  bad : FDRep ℂ Wb
  good : FDRep ℂ Wg
  whole : FDRep ℂ (Wb × Wg)
  B : Type
  C : Type
  T : Type
  U : Type
  R : Type
  S : Type
  b : Evaluation (realize bad) B U (U → ℂ)
  g : Evaluation (realize good) C R (R → ℂ)
  t : Evaluation (realize whole) T S (S → ℂ)
  inc : (outer (realize bad) (realize good)).IntertwiningMap (realize whole)
  inj : Function.Injective inc
  basal (i : B) (j : C) : ∃ k, inc (b.basal i ⊗ₜ[ℂ] g.basal j) = t.basal k

attribute [instance] WallProduct.badGroup WallProduct.goodGroup WallProduct.fb WallProduct.fg

namespace WallProduct
variable (P : WallProduct)

def product := P.b.tensor P.g

def wall := P.product.onWall P.t P.inc

theorem survives (u : P.U × P.R) :
    ∃ v, P.wall (P.product.irr u) = P.t.irr v := by
  apply P.product.sends_irr P.t P.inc P.inj
  rintro ⟨x,y⟩
  change ∃ k, P.inc (P.b.basal.tensorProduct P.g.basal (P.b.lift x,P.g.lift y)) =
    P.t.basal k
  rw [Basis.tensorProduct_apply]
  exact P.basal _ _

def join (u : P.U × P.R) : P.S := (P.survives u).choose

theorem join_irr (x : P.U) (y : P.R) :
    P.wall (P.b.irr x ⊗ₜ[ℂ] P.g.irr y) = P.t.irr (P.join (x,y)) := by
  rw [← Basis.tensorProduct_apply]
  exact (P.survives (x,y)).choose_spec

theorem injective : Function.Injective P.join :=
  P.product.label_injective P.t P.inc P.inj P.join (fun u ↦ (P.survives u).choose_spec)

end WallProduct

/-- Compatibility (9.5) may be checked after forgetting the packet
condition. Surjectivity is not part of this structure. -/
structure OnPackets {A R U : Type} (m : A × R → U) where
  model : WallProduct
  left : A ↪ model.U
  right : R ↪ model.R
  view : U → model.S
  square (x : A) (y : R) : view (m (x,y)) = model.join (left x,right y)

theorem OnPackets.injective {A R U : Type} {m : A × R → U}
    (D : OnPackets m) : Function.Injective m := by
  rintro ⟨a,r⟩ ⟨b,s⟩ h
  have he := congrArg D.view h
  rw [D.square,D.square] at he
  obtain ⟨hl,hr⟩ := Prod.mk.inj (D.model.injective he)
  exact Prod.ext (D.left.injective hl) (D.right.injective hr)

end BMSZ.Counting.Continuation
