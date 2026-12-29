import CombUnipotent.AC.ReesJointQuotient
import CombUnipotent.AC.ReesLowering
import CombUnipotent.AC.ReesLoweringSwap
import CombUnipotent.AC.ReesVanishLayer
import CombUnipotent.AC.ReesVanishQuotient

/-! # Lowering maps kill the two terms without divisibility in the operator algebra
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (p q : End A M)
    {k : Type} [Field k] [Algebra k A]

theorem joint_vanish (z : A) (hz : (∀ x : M, z • x ∈ p.range ⊔ q.range) ∧
    (∀ x : M, x ∈ p.range ⊓ q.range → z • x ∈ (p * q).range)) :
    jointMap p q k z = 0 :=
  (joint_kernel p q z).mpr
    ⟨vanishes_on_origin _ _ hz.1,vanishes_on_interval _ _ _ hz.2⟩

/-- The lowering map may be defined on the underlying family only. -/
theorem joint_lowering (z : A) (d : M → M)
    (hz : ∀ x, z • x = p (d x)) (hd : ∀ x, d (q x) = q (d x)) :
    jointMap p q k z = 0 :=
  joint_vanish p q z (lowering_maps p q z d hz hd)

theorem joint_parameters (h : Commute p q) (a b : A)
    (ha : ∀ x : M, p x = a • x) (hb : ∀ x : M, q x = b • x) :
    jointMap p q k a = 0 ∧ jointMap p q k b = 0 :=
  ⟨joint_lowering p q a id (fun x ↦ (ha x).symm) (fun _ ↦ rfl),
    joint_vanish p q b (lowering_swap q p b h.symm
      (lowering_maps q p b id (fun x ↦ (hb x).symm) (fun _ ↦ rfl)))⟩

end BMSZ.AC.Rees
