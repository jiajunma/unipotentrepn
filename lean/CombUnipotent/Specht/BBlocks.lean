import CombUnipotent.Specht.RestrictedD
import CombUnipotent.CountingProof.CartanB

/-! # Original order of the four inducing factors in Proposition 8.2 for type B -/

noncomputable section

namespace BMSZ.Counting.Wreath
open Equiv Representation Module Finset
open scoped Classical TensorProduct

open SignedPerm Paired Roots Source DualPart DualPart.Weyl Orbit Pieri

def rotate (K X Y Z : Type) : ((K ⊕ X) ⊕ Y) ⊕ Z ≃ ((K ⊕ Z) ⊕ X) ⊕ Y :=
  (sumCongr (sumAssoc _ _ _) (Equiv.refl _)).trans <|
    (sumAssoc _ _ _).trans <| (sumCongr (Equiv.refl _) (sumComm _ _)).trans <|
      (sumAssoc _ _ _).symm.trans (sumAssoc _ _ _).symm

theorem rotate_blocks {K X Y Z : Type} (g : SignedPerm K)
    (x : SignedPerm X) (y : SignedPerm Y) (z : SignedPerm Z) :
    rename (rotate K X Y Z) (blocks (blocks (blocks (g,x),y),z)) =
      blocks (blocks (blocks (g,z),x),y) := by
  refine SignedPerm.ext (Equiv.ext fun k ↦ ?_) (funext fun k ↦ ?_) <;>
    obtain ⟨((u|v)|w)|l,rfl⟩ := (rotate K X Y Z).surjective k
  all_goals
    first | rw [rename_perm] | rw [rename_sign]
    simp [rotate]

def BSource (t a s r : ℕ) := (((paired t).ordinaryBlock false a).append true true s).append true true r

theorem B_mult (t a s r : ℕ) (P Q : YoungDiagram) :
    (datum .Bplus (t,(s,r),a)).mult P Q = (BSource t a s r).mult P Q := by
  let e : (((H (Fin t) × SignedPerm (Fin s)) × SignedPerm (Fin r)) × Perm (Fin a)) ≃
      (((H (Fin t) × Perm (Fin a)) × SignedPerm (Fin s)) × SignedPerm (Fin r)) :=
    { toFun x := (((x.1.1.1,x.2),x.1.1.2),x.1.2)
      invFun x := (((x.1.1.1,x.1.2),x.2),x.1.1.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  refine Source.transport _ _ P Q (rotate (Doubled (Fin t)) (Fin s) (Fin r) (Fin a)) e ?_ ?_
  · rintro ⟨⟨⟨g,x⟩,y⟩,z⟩
    exact rotate_blocks g.val x y (permute z)
  · rintro ⟨⟨⟨g,x⟩,y⟩,z⟩
    change eta g⁻¹ * factor true true x⁻¹ * factor true true y⁻¹ * ordinary false z⁻¹ =
      eta g⁻¹ * ordinary false z⁻¹ * factor true true x⁻¹ * factor true true y⁻¹
    simp [ordinary]

theorem B_constraints (t a s r p q n : ℕ) (hn : p + q = 2*n + 1) :
    (2*t + a + 2*r ≤ p ∧ p ≤ 2*t + a + 2*r + 1 ∧
      2*t + a + 2*s ≤ q ∧ q ≤ 2*t + a + 2*s + 1) ↔
      2*t + a + s + r = n ∧
        (classicalSign .Bplus (t,(s,r),a) = (p,q) ∨
          classicalSign .Bminus (t,(s,r),a) = (p,q)) := by
  change _ ↔ _ ∧
    ((2*t+a+2*r+1,2*t+a+2*s+0) = (p,q) ∨ (2*t+a+2*r+0,2*t+a+2*s+1) = (p,q))
  simp only [Prod.mk.injEq]
  omega

abbrev BAt (xs : DualPart) (γ : RootType) (z : Signs) :=
  Σ w : Selected xs γ, {x : Σ k : Parameters .Bplus,
    Fin ((BSource k.1 k.2.2 k.2.1.1 k.2.1.2).mult (L xs γ w.val) (R xs γ w.val))
       // (if γ = .Bplus then classicalSign .Bplus x.1 else classicalSign .Bminus x.1) = z}

def BEquiv (xs : DualPart) (γ : RootType) (h : γ = .Bplus ∨ γ = .Bminus) (z : Signs) :
    BAt xs γ z ≃ SelectedTerms xs γ z := by
  cases γ <;> simp at h
  all_goals
    exact Equiv.sigmaCongrRight fun w ↦
      (Equiv.sigmaCongrRight fun (k : Parameters .Bplus) ↦ finCongr
        (B_mult k.1 k.2.2 k.2.1.1 k.2.1.2 _ _).symm).subtypeEquiv fun _ ↦ Iff.rfl

end BMSZ.Counting.Wreath
