import CombUnipotent.AC.ReesAxis
import CombUnipotent.AC.ReesAtZero
import CombUnipotent.AC.ReesJointAnnihilator

/-! # The operator algebra on both terms of the origin formula
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (p q : End A M)

/-- The ordinary origin together with the intersection correction, before
any restriction to a smaller closed support. -/
abbrev jointModule := (M ⧸ (p.range ⊔ q.range)) × layer (p * q).range (p.range ⊓ q.range)

/-- Operators modulo their common annihilator on the two terms. -/
abbrev jointAlgebra := A ⧸ Module.annihilator A (jointModule p q)

/-- Specialization retaining exactly the operators seen on the two terms. -/
def jointMap (k : Type) [Field k] [Algebra k A] : A →ₐ[k] jointAlgebra p q :=
  Ideal.Quotient.mkₐ k _

variable {k : Type} [Field k] [Algebra k A]

theorem joint_onto : Function.Surjective (jointMap p q k) :=
  Ideal.Quotient.mkₐ_surjective _ _

theorem joint_kernel (z : A) :
    jointMap p q k z = 0 ↔ (∀ x : M ⧸ (p.range ⊔ q.range), z • x = 0) ∧
      (∀ x : layer (p * q).range (p.range ⊓ q.range), z • x = 0) :=
  simultaneous_annihilator (k := k) (X := M ⧸ (p.range ⊔ q.range))
    (Y := layer (p * q).range (p.range ⊓ q.range)) z

theorem joint_origin :
    killed (jointMap p q k).toRingHom (ModuleCat.of A (M ⧸ (p.range ⊔ q.range))) :=
  fun z hz ↦ ((joint_kernel p q (k := k) z).mp hz).1

theorem joint_correction :
    killed (jointMap p q k).toRingHom
      (ModuleCat.of A (layer (p * q).range (p.range ⊓ q.range))) :=
  fun z hz ↦ ((joint_kernel p q (k := k) z).mp hz).2

end BMSZ.AC.Rees
