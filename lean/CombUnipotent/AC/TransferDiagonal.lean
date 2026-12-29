import CombUnipotent.AC.TransferAntipode

/-! # Moving a complete incoming word through a diagonal tensor quotient -/

noncomputable section

namespace BMSZ.AC.IdealTransfer
open Module UniversalEnvelopingAlgebra
open scoped Classical
attribute [local instance 2000] LieRing.ofAssociativeRing

variable {L : Type} [LieRing L] [LieAlgebra ℂ L]
  {W : Type} [Ring W] [Algebra ℂ W]
  (ρ : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] W)
  {P M T : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup T] [Module ℂ T] (a : W →ₐ[ℂ] End ℂ P)
  (d : UniversalEnvelopingAlgebra ℂ L →ₐ[ℂ] End ℂ M)
  (q : P →ₗ[ℂ] M →ₗ[ℂ] T)

/-- The equation for Lie classes in any further quotient of diagonal coinvariants. -/
def Diagonal : Prop :=
  ∀ (z : L) p m, q (a (ρ (ι ℂ z)) p) m + q p (d (ι ℂ z) m) = 0

theorem move_word (h : Diagonal ρ a d q) (u : UniversalEnvelopingAlgebra ℂ L) :
    ∀ p m, q (a (ρ (antipode L u)) p) m = q p (d u m) := by
  have hu : u ∈ Algebra.adjoin ℂ (Set.range (ι ℂ : L →ₗ⁅ℂ⁆ UniversalEnvelopingAlgebra ℂ L)) := by
    rw [Counting.Continuation.AV.enveloping_generated]
    trivial
  induction hu using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨z,rfl⟩ := hu
    intro p m
    rw [antipode_letter,map_neg,map_neg,LinearMap.neg_apply,map_neg,LinearMap.neg_apply]
    exact (neg_eq_iff_add_eq_zero).mpr (h z p m)
  | algebraMap c =>
    intro p m
    rw [antipode_scalar,Algebra.algebraMap_eq_smul_one,map_smul,map_one,map_smul,map_one,
      LinearMap.smul_apply,Module.End.one_apply,map_smul,LinearMap.smul_apply,
      map_smul,map_one,LinearMap.smul_apply,Module.End.one_apply,map_smul]
  | add u v _ _ hu hv =>
    intro p m
    rw [map_add,map_add,map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,
      hu,hv,map_add,LinearMap.add_apply,map_add]
  | mul u v _ _ hu hv =>
    intro p m
    rw [antipode_mul,map_mul,map_mul,Module.End.mul_apply,hv,hu,map_mul,Module.End.mul_apply]

theorem move_incoming (h : Diagonal ρ a d q) (u : UniversalEnvelopingAlgebra ℂ L)
    (p : P) (m : M) : q (a (ρ u) p) m = q p (d (antipode L u) m) := by
  rw [← move_word ρ a d q h (antipode L u),antipode_involutive L u]

end BMSZ.AC.IdealTransfer
