import CombUnipotent.Cartans.RealParameterSpCross
import CombUnipotent.Cartans.RealParameterBDelta

/-! # Equivariance of actual and descended differentials -/

noncomputable section

namespace BMSZ.Counting.CartanSp.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open CartanB Sum RealTorus
variable {t k : ℕ} {A B G : Type}

open CartanB.Langlands (residue_left lattice_apply product_sign)

abbrev N (t k : ℕ) (A : Type) := Normal (Fin t) A k
def Covariant (d : Roots t k A) : Prop :=
  ∀ (g : N t k A) q, delta (d (includeNormal g * q)) =
    lattice (Equiv.refl _) (includeNormal g) (delta (d q))

variable {d : Roots t k A} (m : Bool) (e : B ⊕ G ≃ Axis t k A)
  (g : N t k A) (q : SignedPerm (Axis t k A))

theorem compact_sign (j : Fin k) :
    unitSign (includeNormal g) ((includeNormal g).π (compactAxis j)) = 1 := by
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  rw [unitSign_val,inv_sign]
  simp
  rfl

theorem correction_left :
    lattice (Equiv.refl _) (includeNormal g) (Meta.correction m) = Meta.correction m := by
  funext x
  obtain ⟨i,rfl⟩ := (includeNormal g).π.surjective x
  rw [lattice_apply,refl_symm,refl_apply]
  rcases i with x|((j|u)|a)
  · exact mul_zero _
  · rw [show inr (inl (inl j)) = compactAxis (T := Fin t) (A := A) j from rfl,compact_sign]
    exact one_mul _
  · exact Fin.elim0 u
  · exact mul_zero _

theorem base_left (h : Covariant d) :
    baseWeight m e d (includeNormal g * q) =
      lattice (Equiv.refl _) (includeNormal g) (baseWeight m e d q) := by
  funext x
  obtain ⟨i,rfl⟩ := (includeNormal g).π.surjective x
  rw [baseWeight,h g q,Pi.add_apply,lattice_apply,lattice_apply]
  have he : halfOf m e (includeNormal g * q) ((includeNormal g).π i) = halfOf m e q i :=
    congrArg (fun x ↦ x == m) (residue_left e (expand g) q i)
  simp only [baseWeight,Directions.twiceWeight,he,product_sign,Units.val_mul,
    refl_symm,refl_apply,Pi.zero_apply,mul_zero,add_zero,Pi.add_apply,mul_add]
  cases halfOf m e q i <;> simp

theorem normalized_left (h : Covariant d) :
    baseWeight m e d (includeNormal g * q) - Meta.correction m =
      lattice (Equiv.refl _) (includeNormal g) (baseWeight m e d q - Meta.correction m) := by
  rw [base_left m e g q h,map_sub,correction_left]

end BMSZ.Counting.CartanSp.Langlands
