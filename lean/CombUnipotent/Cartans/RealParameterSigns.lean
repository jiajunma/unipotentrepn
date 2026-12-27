import CombUnipotent.Cartans.RealParameterB

/-! # Transport of lattice weights and the doubled shift under real conjugation -/

noncomputable section

namespace BMSZ.Counting.CartanB.Langlands
open Equiv Finset SignedPerm Paired Wreath Wreath.TypeD
open scoped Classical ComplexConjugate Real

open Sum RealTorus
variable {I J : Type}

theorem product_sign (g q : SignedPerm I) (i : I) :
    unitSign (g*q) (g.π i) = unitSign g (g.π i) * unitSign q i := by
  apply Units.ext
  apply Int.cast_injective (α := ℂ)
  rw [Units.val_mul,Int.cast_mul,unitSign_val,unitSign_val,unitSign_val,
    mul_inv_rev,mul_sign,inv_perm,Perm.inv_def,symm_apply_apply,mul_comm]

theorem lattice_apply (e : I ≃ J) (g : SignedPerm J) (n : I → ℤ) (i : J) :
    lattice e g n (g.π i) = (unitSign g (g.π i)).val * n (e.symm i) := by
  change _ * n (e.symm (g.π.symm (g.π i))) = _
  rw [symm_apply_apply]

theorem lattice_product (e : I ≃ J) (g q : SignedPerm J) (n : I → ℤ) :
    lattice e (g*q) n = lattice (Equiv.refl _) g (lattice e q n) := by
  funext x
  obtain ⟨i,rfl⟩ := g.π.surjective x
  rw [lattice_apply]
  change (unitSign (g*q) _).val * n (e.symm ((g*q).π.symm (g.π i))) =
    _ * ((unitSign q i).val * n (e.symm (q.π.symm i)))
  rw [product_sign,Units.val_mul,mul_assoc]
  change _ * (_ * n (e.symm (q.π.symm (g.π.symm (g.π i))))) = _
  rw [symm_apply_apply]

variable {t s r : ℕ} {A B G : Type}
abbrev N (t s r : ℕ) (A : Type) := RealWeyl (Fin t) A (Fin s) (Fin r)

/-- Equivariance of (4.2) under the real normalizer. -/
def Covariant (d : ChoiceOfRoots t s r A) : Prop :=
  ∀ (g : N t s r A) q, (d (realIncl g * q)).twiceDelta =
    lattice (Equiv.refl _) (realIncl g) (d q).twiceDelta

variable {d : ChoiceOfRoots t s r A} (e : B ⊕ G ≃ Axis t s r A)
  (g : N t s r A) (q : SignedPerm (Axis t s r A))

theorem residue_left (i : Axis t s r A) :
    residue e (realIncl g * q) ((realIncl g).π i) = residue e q i := by
  change (e.symm (q.π.symm ((realIncl g).π.symm ((realIncl g).π i)))).isRight = _
  rw [symm_apply_apply]
  rfl

theorem base_left (h : Covariant d) :
    baseWeight e d (realIncl g * q) =
      lattice (Equiv.refl _) (realIncl g) (baseWeight e d q) := by
  funext x
  obtain ⟨i,rfl⟩ := (realIncl g).π.surjective x
  rw [baseWeight,h g q,Pi.add_apply,lattice_apply,lattice_apply]
  simp only [baseWeight,Directions.twiceWeight,residue_left,product_sign,Units.val_mul,
    refl_symm,refl_apply,Pi.zero_apply,mul_zero,add_zero,Pi.add_apply,mul_add]
  cases residue e q i <;> simp

end BMSZ.Counting.CartanB.Langlands
