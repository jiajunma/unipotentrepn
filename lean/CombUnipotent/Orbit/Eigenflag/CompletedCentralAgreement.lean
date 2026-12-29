import CombUnipotent.Orbit.Eigenflag.CentralPolynomialAgreement
import CombUnipotent.Orbit.Eigenflag.ImageCompletion

/-! # The common restriction through a reduced separated target -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {o : Bool} {k : ℕ}
  {τ δ : Type} [Finite τ]
  {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)} {S : Set (C.g × ℂ)}
  {a c : τ → TrivSqZeroExt ℂ ℂ}
  {q : C.g →ₗ[ℂ] orbit_directions C T}
  {u : orbit_directions C T ≃ₗ[ℂ] (δ → ℂ)} {W : Option δ → MvPolynomial τ ℂ}

variable {D : Type} [CommRing D] [Algebra ℂ D] {J : Ideal D}
  {s : MvPolynomial τ ℂ}

open AdicCompletion
variable {g l : image_completion T xs k b →ₐ[ℂ] D}

omit [FiniteDimensional ℂ V] [Finite τ] in
theorem completed_image_equations
    (g : image_completion T xs k b →ₐ[ℂ] D) :
    image_equations T xs k b ≤ RingHom.ker (g.comp (image_class T xs k b)).toRingHom := by
  intro f hf
  change g (of _ _ (Ideal.Quotient.mk (image_equations T xs k b) f)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, _root_.map_zero, _root_.map_zero]

omit [FiniteDimensional ℂ V] in
theorem pointed_image_class
    (hg : ∀ a ∈ image_origin T xs k b, g (of _ _ a) ∈ J)
    (f : MvPolynomial τ ℂ) (hf : aeval (b 0) f = 0) :
    g (image_class T xs k b f) ∈ J := by
  rw [_root_.map_zero] at hf
  exact hg _ (Ideal.mem_map_of_mem _ ((variables_test _).mpr hf))

/-- In a reduced separated target, killing the scalar and fixing
the orbit coordinates determine the full map out of the completed
image. Pointedness is only required on ordinary classes. -/
theorem completed_central_agreement [IsReduced D] [IsHausdorff J D]
    (hp : Partition o xs) (he : C.ε = if o then 1 else -1)
    (ht : T ∈ C.g) (hc : HasColumns T (glInduce o xs [k]))
    (hq : ∀ x : orbit_directions C T, q ⟨x,directions_le ht x.prop⟩ = x)
    (hw : linear_model b (parameter_coordinates u) (orbit_base_projection q) W)
    (hg : ∀ a ∈ image_origin T xs k b, g (of _ _ a) ∈ J)
    (hl : ∀ a ∈ image_origin T xs k b, l (of _ _ a) ∈ J)
    (hs : g (image_class T xs k b (W none)) = 0)
    (hw' : ∀ i, g (image_class T xs k b (W i)) = l (image_class T xs k b (W i))) :
    g = l := by
  have ha := central_polynomial_agreement hp he ht hc hq hw (completed_image_equations g)
    (completed_image_equations l) (pointed_image_class hg) (pointed_image_class hl) hs hw'
  refine completed_point_agreement (IsNoetherian.noetherian _) hg hl ?_
  intro a
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  exact DFunLike.congr_fun ha f

end BMSZ.Orbit.Eigenflag
