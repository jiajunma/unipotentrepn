import CombUnipotent.Orbit.Eigenflag.DifferenceIdeal

/-! # Restriction to fixed indices with a common coefficient map -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {B D ι : Type*} [CommRing B] [CommRing D]

/-- Evaluate on the fixed indices and restrict the corresponding factors. -/
def fixed_evaluation (π : Equiv.Perm ι) (r : B →+* D) :
    (ι → B) →+* ({i // π i = i} → D) :=
  RingHom.pi fun i ↦ r.comp (Pi.evalRingHom _ i.val)

theorem fixed_evaluation_apply (π : Equiv.Perm ι) (r : B →+* D) (x : ι → B)
    (i : {i // π i = i}) :
    fixed_evaluation π r x i = r (x i.val) := rfl

theorem fixed_evaluation_surjective (π : Equiv.Perm ι) {r : B →+* D}
    (hr : Function.Surjective r) : Function.Surjective (fixed_evaluation π r) := by
  classical
  intro y
  choose a ha using fun i ↦ hr (y i)
  refine ⟨fun i ↦ if h : π i = i then a ⟨i,h⟩ else 0,funext fun i ↦ ?_⟩
  rw [fixed_evaluation_apply,dite_eq_left i.prop]
  exact ha i

end BMSZ.Orbit.Eigenflag
