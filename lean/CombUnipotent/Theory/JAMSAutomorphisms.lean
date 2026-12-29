import CombUnipotent.Theory.JAMSActionLaws

/-! # The action on the enveloping algebra and the fixed algebra in JAMS (2.1) -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.Family
open BMSZ.Theory.Paper.JAMS
open Matrix UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The full complex group acts on the enveloping algebra by conjugation.
Inverting the group element supplies the inverse of the lifted endomorphism. -/
def fullAction (f : Family) (n : ℕ) : f.fullGroup n →* (f.U n ≃ₐ[ℂ] f.U n) where
  toFun g := AlgEquiv.ofAlgHom (liftAction g) (liftAction g⁻¹)
    (by rw [← lift_mul, mul_inv_cancel, lift_one])
    (by rw [← lift_mul, inv_mul_cancel, lift_one])
  map_one' := by
    apply AlgEquiv.ext
    intro x
    change liftAction (1 : f.fullGroup n) x = x
    rw [lift_one]
    rfl
  map_mul' g h := by
    apply AlgEquiv.ext
    intro x
    change liftAction (g * h) x = liftAction g (liftAction h x)
    rw [lift_mul]
    rfl

/-- The fixed algebra in (2.1), defined before making any centrality claim. -/
def invariants (f : Family) (n : ℕ) : Subalgebra ℂ (f.U n) where
  carrier := {u | ∀ g : f.fullGroup n, f.fullAction n g u = u}
  algebraMap_mem' c g := (f.fullAction n g).commutes c
  add_mem' := fun {a b} ha hb g ↦ (map_add _ _ _).trans (congrArg₂ (· + ·) (ha g) (hb g))
  mul_mem' := fun {a b} ha hb g ↦ (map_mul _ _ _).trans (congrArg₂ (· * ·) (ha g) (hb g))

end BMSZ.Theory.Paper.JAMS.Family
