import CombUnipotent.AC.ReesFirstOperators

/-! # Centrality of the surviving parameter on the faithful quotient
-/

noncomputable section
namespace BMSZ.AC.Rees
open Module Orbit
open scoped Classical

variable {A M : Type} [Ring A] [AddCommGroup M] [Module A M]
    (p q : End A M) (h : Commute p q)
variable (k : Type) [Field k] [Algebra k A]

theorem first_central (a : A) (ha : ∀ x, p x = a • x) (r : firstAlgebra p q h) :
    Commute r (firstMap p q h k a) := by
  obtain ⟨z,rfl⟩ := first_map_onto p q h (k := k) r
  change firstMap p q h k z * firstMap p q h k a = firstMap p q h k a * firstMap p q h k z
  apply sub_eq_zero.mp
  rw [← map_mul,← map_mul,← map_sub,first_kernel]
  intro l
  rw [sub_smul,mul_smul,mul_smul,← first_smul p q h a ha,← first_smul p q h a ha,
    map_smul,sub_self]

end BMSZ.AC.Rees
