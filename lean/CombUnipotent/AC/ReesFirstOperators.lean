import CombUnipotent.AC.ReesFirstLattice
import CombUnipotent.AC.ReesJointQuotient

/-! # The faithful operator algebra of an individual axis
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (p q : End A M) (h : Commute p q)

/-- This algebra still retains the surviving parameter. -/
abbrev firstAlgebra := A ⧸ Module.annihilator A (firstLattice p q h)

def firstMap (k : Type) [Field k] [Algebra k A] : A →ₐ[k] firstAlgebra p q h :=
  Ideal.Quotient.mkₐ k _

variable {k : Type} [Field k] [Algebra k A]

theorem first_map_onto : Function.Surjective (firstMap p q h k) :=
  Ideal.Quotient.mkₐ_surjective _ _

theorem first_kernel (a : A) :
    firstMap p q h k a = 0 ↔ ∀ l : firstLattice p q h, a • l = 0 := by
  change Ideal.Quotient.mk (Module.annihilator A (firstLattice p q h)) a = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem,Module.mem_annihilator]

theorem first_killed :
    killed (firstMap p q h k).toRingHom (firstLattice p q h) :=
  fun a ha ↦ (first_kernel p q h a (k := k)).mp ha

theorem first_operator_zero (a : A) (ha : ∀ x : M, a • x ∈ q.range) :
    firstMap p q h k a = 0 :=
  (first_kernel p q h a (k := k)).mpr (first_annihilator p q h a ha)

end BMSZ.AC.Rees
