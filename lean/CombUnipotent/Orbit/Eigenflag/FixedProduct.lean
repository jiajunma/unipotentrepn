import CombUnipotent.Orbit.Eigenflag.FixedEvaluation
import CombUnipotent.Orbit.Eigenflag.FixedProductMembership

/-! # The scheme of fixed points on a finite disjoint union -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag

variable {B D ι : Type*} [CommRing B] [CommRing D] [Finite ι]
  {u : B →+* B} {r : B →+* D}

theorem fixed_evaluation_kernel (π : Equiv.Perm ι) (hk : difference_ideal u = RingHom.ker r) :
    difference_ideal (product_action π u) = RingHom.ker (fixed_evaluation π r) := by
  ext x
  rw [fixed_product_mem_iff, hk, RingHom.mem_ker]
  exact ⟨fun h ↦ funext fun i ↦ h i.val i.prop,fun h i hi ↦ congrFun h ⟨i,hi⟩⟩

/-- Restriction realizes the full fixed scheme of the product. A moved
factor contributes nothing, also when no factor survives. -/
theorem fixed_product (π : Equiv.Perm ι) (hr : Function.Surjective r)
    (hk : difference_ideal u = RingHom.ker r) :
    ∃ F : ((ι → B) ⧸ difference_ideal (product_action π u)) ≃+*
        ({i // π i = i} → D),
      ∀ (x : ι → B) (i : {i // π i = i}), F (Ideal.Quotient.mk _ x) i = r (x i.val) :=
  ⟨(Ideal.quotEquivOfEq (fixed_evaluation_kernel π hk)).trans
    (RingHom.quotientKerEquivOfSurjective (fixed_evaluation_surjective π hr)), fun _ _ ↦ rfl⟩

end BMSZ.Orbit.Eigenflag
