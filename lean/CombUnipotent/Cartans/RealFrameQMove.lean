import CombUnipotent.Cartans.RealFrameQCoordinates

/-! # Pair transport in the difference and sum conventions -/

noncomputable section

namespace BMSZ.Counting.CartanQ.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB RealTorus Sum
variable {t s r : ℕ} {B G : Type}

open RealMatrix Standard
open CartanB.Langlands.Chamber (Plane)
variable {T K : Type} (a : T ≃ Fin t) (b : K ≃ Plane s r)

variable {L : Type} [Group L] (φ : L →* SignedPerm K)
open Roots

theorem move_alternate : rename (doubleMap a) (alternate T) = alternate (Fin t) := by
  refine SignedPerm.ext (Equiv.ext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    obtain ⟨j,rfl⟩ := (doubleMap a).surjective i
  · rw [rename_perm]; rfl
  · rw [rename_sign]; rfl

theorem move_reorder (g : H T) : movePairs a (reorder _ g) = reorder _ (movePairs a g) := by
  apply Subtype.ext
  change rename (doubleMap a) (alternate T * g.val * (alternate T)⁻¹) = _
  rw [map_mul,map_mul,map_inv,move_alternate]
  rfl

def move : H T × L ≃ H (Fin t) × L where
  toFun g := (movePairs a g.1,g.2)
  invFun g := (movePairs a.symm g.1,g.2)
  left_inv g := Prod.ext (Subtype.ext (rename_symm (doubleMap a) g.1.val)) rfl
  right_inv g := Prod.ext (Subtype.ext (rename_symm (doubleMap a).symm g.1.val)) rfl

theorem move_real (g : H T × L) :
    rename (pad a b) (realMap _ φ g) = rename (Q.pad _ b) (realMap _ φ (move a g)) := by
  change rename (Q.pad _ b) (rename (Equiv.sumCongr (doubleMap a) (Equiv.refl _))
    (blocks ((reorder _ g.1).val,φ g.2))) = _
  rw [rename_blocks]
  have he : rename (Equiv.refl _) (φ g.2) = φ g.2 :=
    SignedPerm.ext (Equiv.ext fun _ ↦ rfl) rfl
  rw [he]
  change rename (Q.pad _ b) (blocks ((movePairs a (reorder _ g.1)).val,φ g.2)) = _
  rw [move_reorder]
  rfl

theorem move_sign [Fintype T] (χ : L →* ℂ) (g : H T × L) :
    imaginary _ χ (move a g) = imaginary _ χ g := by
  change eta (movePairs a g.1) * χ g.2 = eta g.1 * χ g.2
  rw [eta_apply,eta_apply,← Equiv.prod_comp a]
  congr 1
  apply prod_congr rfl
  intro i _
  exact rename_sign (doubleMap a) g.1.val (i,false)

end BMSZ.Counting.CartanQ.Langlands
