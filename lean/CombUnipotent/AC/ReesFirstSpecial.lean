import CombUnipotent.AC.ReesFirstSpace

/-! # Projection of the first lattice to the joint symbol
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (p q : End A M) (h : Commute p q)
variable (k : Type) [Field k] [Algebra k A]

variable {R : Type} [Ring R] [Algebra k R] (σ : A →ₐ[k] R)
    (hs : Function.Surjective σ) (hz : killed σ.toRingHom (finalFibre p q h))

/-- The ordinary quotient of the saturated lattice, read in the common
operator ring of the two final fibres. -/
def firstSpecial : firstSpace p q h k →+ atZero σ.toRingHom hs (finalFibre p q h) hz :=
  (firstParameter p q h).range.mkQ.toAddMonoidHom

theorem first_special_onto : Function.Surjective (firstSpecial p q h k σ hs hz) :=
  (firstParameter p q h).range.mkQ_surjective

theorem first_special_zero (l : firstSpace p q h k) :
    firstSpecial p q h k σ hs hz l = 0 ↔ l ∈ (firstScalar p q h k).range :=
  by
  change (firstParameter p q h).range.mkQ (show firstLattice p q h from l) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

theorem first_special_smul (a : A) (l : firstSpace p q h k) :
    firstSpecial p q h k σ hs hz (firstMap p q h k a • l) =
      σ a • firstSpecial p q h k σ hs hz l := by
  let g := firstSpecial p q h k σ hs hz
  have eq : firstMap p q h k a • l = (a • (show firstLattice p q h from l)) :=
    smul_zero_action (firstMap p q h k).toRingHom (first_map_onto p q h)
      (first_killed p q h) a l
  rw [eq]
  exact (map_smul (firstParameter p q h).range.mkQ a (show firstLattice p q h from l)).trans
    (smul_zero_action σ.toRingHom hs hz a (g l)).symm

theorem first_special_scalar (l : firstSpace p q h k) :
    firstSpecial p q h k σ hs hz (firstScalar p q h k l) = 0 :=
  (first_special_zero p q h k σ hs hz _).mpr ⟨l,rfl⟩

end BMSZ.AC.Rees
