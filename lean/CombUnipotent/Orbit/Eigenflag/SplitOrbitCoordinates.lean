import CombUnipotent.Orbit.Eigenflag.EquivariantOrbitProjection
import CombUnipotent.Orbit.Eigenflag.InvolutionPair
import CombUnipotent.Orbit.Eigenflag.CartanPolynomial

/-! # Signed common coordinates preserving the original scalar -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V}

/-- Signed coordinates for an involution. Either summand may have
dimension zero. -/
theorem split_coordinates (F : Module.End ℂ V) (hf : Function.Involutive F) :
    ∃ n m : ℕ, ∃ u : V ≃ₗ[ℂ] (Fin n ⊕ Fin m → ℂ),
      (∀ x i, u (F x) (Sum.inl i) = u x (Sum.inl i)) ∧
      (∀ x j, u (F x) (Sum.inr j) = -u x (Sum.inr j)) := by
  obtain ⟨r,hp,hn⟩ := involution_pair F hf
  let a := (Module.finBasis ℂ (LinearMap.ker (F - LinearMap.id))).equivFun
  let b := (Module.finBasis ℂ (LinearMap.ker (F + LinearMap.id))).equivFun
  let e := r.trans (a.prodCongr b)
  refine ⟨_,_,e.trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℂ ℂ).symm,?_,?_⟩
  · intro x i
    change a (r (F x)).1 i = a (r x).1 i
    rw [hp]
  · intro x j
    change b (r (F x)).2 j = -b (r x).2 j
    rw [hn,map_neg,Pi.neg_apply]

/-- In the common coordinates, the first block is fixed by minus
theta and the second block is negated. -/
theorem split_orbit_coordinates (ht : T ∈ C.p) :
    ∃ n m : ℕ, ∃ u : orbit_directions C T ≃ₗ[ℂ] (Fin n ⊕ Fin m → ℂ),
      (∀ x i, u (cartan_orbit ht x) (Sum.inl i) = u x (Sum.inl i)) ∧
      (∀ x j, u (cartan_orbit ht x) (Sum.inr j) = -u x (Sum.inr j)) :=
  split_coordinates _ (cartan_orbit_sq ht)

open MvPolynomial
variable {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {α β : Type} {q : C.g →ₗ[ℂ] orbit_directions C T}
  {u : orbit_directions C T ≃ₗ[ℂ] (α ⊕ β → ℂ)}
  {W : Option (α ⊕ β) → MvPolynomial τ ℂ}

omit [FiniteDimensional ℂ V] in
/-- The polynomial coordinate functions have the same signs. The
distinguished coordinate remains the original scalar polynomial. -/
theorem signed_linear_model (ht : T ∈ C.p)
    (hq : ∀ y : C.g, q (cartan_matrix C y) = cartan_orbit ht (q y))
    (hp : ∀ x i, u (cartan_orbit ht x) (Sum.inl i) = u x (Sum.inl i))
    (hn : ∀ x j, u (cartan_orbit ht x) (Sum.inr j) = -u x (Sum.inr j))
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W) :
    cartan_polynomial b (W none) = W none ∧
    (∀ i, cartan_polynomial b (W (some (Sum.inl i))) = W (some (Sum.inl i))) ∧
    (∀ j, cartan_polynomial b (W (some (Sum.inr j))) = -W (some (Sum.inr j))) := by
  refine ⟨cartan_polynomial_scalar (hw none),?_,?_⟩
  · intro i
    apply polynomial_ext b
    intro y
    rw [cartan_polynomial_eval,hw,hw,equivariant_orbit_base ht hq]
    exact hp (q y.1) i
  · intro j
    apply polynomial_ext b
    intro y
    rw [cartan_polynomial_eval,hw,map_neg,hw,equivariant_orbit_base ht hq]
    exact hn (q y.1) j

end BMSZ.Orbit.Eigenflag
