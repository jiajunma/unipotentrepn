import CombUnipotent.Orbit.Eigenflag.CartanIncidence
import CombUnipotent.Orbit.Eigenflag.IncidenceImage

/-! # Minus the Cartan involution preserves the centred image -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool}

variable {s : ℂ} {k i : ℕ}

/-- The linear involution on the translated matrix variable. -/
def cartan_matrix (C : ClassicalSpace V) : Module.End ℂ C.g :=
  ((-C.theta).domRestrict C.g).codRestrict C.g
    (fun A ↦ C.g.neg_mem (C.theta_mem_g A.prop))

/-- Keep the scalar fixed while applying minus the Cartan
involution to the matrix coordinate. -/
def cartan_base (C : ClassicalSpace V) : Module.End ℂ (C.g × ℂ) :=
  (cartan_matrix C).prodMap LinearMap.id

omit [FiniteDimensional ℂ V] in
theorem cartan_matrix_apply (C : ClassicalSpace V) (A : C.g) :
    (cartan_matrix C A).val = -C.theta A.val := rfl

omit [FiniteDimensional ℂ V] in
theorem cartan_matrix_sq (C : ClassicalSpace V) (A : C.g) :
    cartan_matrix C (cartan_matrix C A) = A := by
  apply Subtype.ext
  rw [cartan_matrix_apply,cartan_matrix_apply,map_neg,C.theta_sq,neg_neg]

omit [FiniteDimensional ℂ V] in
theorem cartan_base_sq (C : ClassicalSpace V) (y : C.g × ℂ) :
    cartan_base C (cartan_base C y) = y :=
  Prod.ext (cartan_matrix_sq _ _) rfl

omit [FiniteDimensional ℂ V] in
theorem cartan_fixed_iff (C : ClassicalSpace V) (y : C.g × ℂ) :
    cartan_base C y = y ↔ y.1.val ∈ C.p := by
  rw [C.mem_p, and_iff_right y.1.prop]
  constructor
  · intro h
    have e : -C.theta y.1.val = y.1.val := congrArg (fun z : C.g × ℂ ↦ z.1.val) h
    exact neg_eq_iff_eq_neg.mp e
  · intro h
    refine Prod.ext (Subtype.ext ?_) rfl
    change -C.theta y.1.val = y.1.val
    rw [h,neg_neg]

omit [FiniteDimensional ℂ V] in
theorem cartan_translate (ht : T ∈ C.p) (y : C.g × ℂ) :
    T + (cartan_base C y).1.val = -C.theta (T + y.1.val) := by
  change T + -C.theta y.1.val = _
  rw [map_add,(C.mem_p.mp ht).2,neg_add,neg_neg]

theorem cartan_image_preserves (ht : T ∈ C.p) {y : C.g × ℂ}
    (hy : y ∈ incidence_image C T xs k) : cartan_base C y ∈ incidence_image C T xs k := by
  obtain ⟨P,h⟩ := hy
  obtain ⟨Q,hQ⟩ := h.cartan.negate
  refine ⟨Q,?_⟩
  rw [cartan_translate ht]
  exact hQ

/-- Set-theoretic invariance holds for the full incidence image,
without any restriction on the insertion depth or on the ranks
attained by the middle. -/
theorem cartan_image_invariant (ht : T ∈ C.p) (y : C.g × ℂ) :
    cartan_base C y ∈ incidence_image C T xs k ↔ y ∈ incidence_image C T xs k :=
  ⟨fun h ↦ by simpa only [cartan_base_sq] using cartan_image_preserves ht h,
    cartan_image_preserves ht⟩

end BMSZ.Orbit.Eigenflag
