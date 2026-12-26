import CombUnipotent.Specht.SubsetModel

/-! # Frobenius reciprocity and the upper bound for horizontal strips -/

noncomputable section

namespace BMSZ.Counting.Pieri
open OAI.Saxl Finset
open scoped Classical
variable {P Q R S : YoungDiagram} {a b n : ℕ}

open Equiv Representation
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (i : Fin a ↪ Fin n) (σ : Representation ℂ (Perm (Fin a)) V)
  (ρ : Representation ℂ (Perm (Fin n)) W)

/-- Hom on restriction to the setwise stabilizer of im(i). -/
def rowSpace : Submodule ℂ (W →ₗ[ℂ] V) where
  carrier := {F | ∀ (g : Perm (Fin n)) (h : Perm (Fin a)),
    (∀ k, g (i k) = i (h k)) → ∀ x, F (ρ g x) = σ h (F x)}
  zero_mem' := by intro g h _ x; exact (map_zero _).symm
  add_mem' {F H} hF hH := by
    intro g h he x
    exact (congrArg₂ (· + ·) (hF g h he x) (hH g h he x)).trans (map_add _ _ _).symm
  smul_mem' c F hF := by
    intro g h he x
    exact (congrArg (c • ·) (hF g h he x)).trans (map_smul _ c _).symm

def extendRow (F : rowSpace i σ ρ) : ρ.IntertwiningMap (addRow i σ) where
  toLinearMap :=
    { toFun x := ⟨fun g ↦ F.val (ρ g x), by
        intro g h he r
        dsimp only
        rw [map_mul,mul_apply_eq_comp]
        exact F.property g h he _⟩
      map_add' x y := Subtype.ext (funext fun g ↦ by
        change F.val (ρ g (x+y)) = F.val (ρ g x) + F.val (ρ g y)
        rw [map_add,map_add])
      map_smul' c x := Subtype.ext (funext fun g ↦ by
        change F.val (ρ g (c • x)) = c • F.val (ρ g x)
        rw [map_smul,map_smul]) }
  isIntertwining' g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext r
    change F.val (ρ r (ρ g x)) = F.val (ρ (r*g) x)
    rw [map_mul,mul_apply_eq_comp]

def restrictRow (F : ρ.IntertwiningMap (addRow i σ)) : rowSpace i σ ρ :=
  ⟨{ toFun x := (F x).val 1
     map_add' x y := by rw [map_add]; rfl
     map_smul' c x := by rw [map_smul]; rfl },by
    intro g h he x
    change (F (ρ g x)).val 1 = σ h ((F x).val 1)
    rw [IntertwiningMap.isIntertwining ρ (addRow i σ) F]
    change (F x).val (1*g) = _
    rw [← (F x).property g h he,one_mul,mul_one]⟩

def rowReciprocity : rowSpace i σ ρ ≃ₗ[ℂ] ρ.IntertwiningMap (addRow i σ) where
  toFun := extendRow i σ ρ
  invFun := restrictRow i σ ρ
  left_inv F := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change F.val (ρ 1 x) = F.val x
    rw [map_one,one_apply_eq_self]
  right_inv F := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    funext g
    change (F (ρ g x)).val 1 = (F x).val g
    rw [IntertwiningMap.isIntertwining ρ (addRow i σ) F]
    change (F x).val (1*g) = _
    rw [one_mul]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BMSZ.Counting.Pieri
