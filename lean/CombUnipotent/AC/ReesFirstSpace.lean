import CombUnipotent.AC.ReesFirstOperators

/-! # The surviving parameter in the faithful operator algebra
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (p q : End A M) (h : Commute p q)
variable (k : Type) [Field k] [Algebra k A]

/-- The saturated first-axis lattice with its faithful operator action. -/
def firstSpace : ModuleCat.{0} (firstAlgebra p q h) :=
  atZero (firstMap p q h k).toRingHom (first_map_onto p q h)
    (firstLattice p q h) (first_killed p q h)

/-- The scalar parameter still acts by a module endomorphism. -/
def firstScalar : End (firstAlgebra p q h) (firstSpace p q h k) :=
  mapAtZero (firstMap p q h k).toRingHom (first_map_onto p q h)
    (first_killed p q h) (first_killed p q h) (firstParameter p q h)

theorem scalar_regular : Function.Injective (firstScalar p q h k) :=
  first_regular p q h

theorem scalar_smul (a : A) (ha : ∀ x, p x = a • x) (l : firstSpace p q h k) :
    firstScalar p q h k l = firstMap p q h k a • l :=
  (first_smul p q h a ha l).trans
    (smul_zero_action (firstMap p q h k).toRingHom (first_map_onto p q h)
      (first_killed p q h) a l).symm

def firstLift : M →+ firstSpace p q h k :=
  (firstProjection p q h).toAddMonoidHom

theorem first_lift_onto : Function.Surjective (firstLift p q h k) :=
  first_onto p q h

theorem first_lift_smul (a : A) (x : M) :
    firstLift p q h k (a • x) = firstMap p q h k a • firstLift p q h k x :=
  (map_smul (firstProjection p q h) a x).trans
    (smul_zero_action (firstMap p q h k).toRingHom (first_map_onto p q h)
      (first_killed p q h) a (firstProjection p q h x)).symm

end BMSZ.AC.Rees
