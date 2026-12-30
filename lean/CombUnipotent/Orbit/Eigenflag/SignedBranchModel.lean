import CombUnipotent.Orbit.Eigenflag.SplitOrbitCoordinates
import CombUnipotent.Orbit.Eigenflag.LocalBranches
import CombUnipotent.Orbit.Eigenflag.CompletedCartan

/-! # The actual completed graphs in signed common coordinates -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi MvPolynomial

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {xs : DualPart} {o : Bool} {k : ℕ}
  {τ : Type} [Finite τ] {b : (C.g × ℂ) ≃ₗ[ℂ] (τ → ℂ)}
  {e : image_completion T xs k b ≃ₐ[ℂ] image_completion T xs k b}

/-- The same scalar and the same signed variables work on every
completed branch. The dimensions of both blocks come from the tangent
space of the actual orbit at T. -/
theorem signed_branch_model
    (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.p)
    (hc : HasColumns T (induce o k xs)) (ha : cartan_action T xs k b e)
    {s : MvPolynomial τ ℂ} (hs : ∀ y, aeval (b y) s = y.2) :
    ∃ (n m : ℕ) (q : C.g →ₗ[ℂ] orbit_directions C T)
      (u : orbit_directions C T ≃ₗ[ℂ] (Fin n ⊕ Fin m → ℂ))
      (W : Option (Fin n ⊕ Fin m) → MvPolynomial τ ℂ)
      (v : image_completion T xs k b →ₐ[ℂ]
        (central_planes C T xs k → MvPowerSeries (Option (Fin n ⊕ Fin m)) ℂ)),
      (∀ a : orbit_directions C T, q ⟨a,directions_le ht.1 a.prop⟩ = a) ∧
      linear_model b (parameter_coordinates u) (orbit_base_projection q) W ∧
      W none = s ∧ GraphFamily v (fun i ↦ image_class T xs k b (W i))
        (image_class T xs k b s) ∧
      e (image_class T xs k b s) = image_class T xs k b s ∧
      (∀ i, e (image_class T xs k b (W (some (Sum.inl i)))) =
        image_class T xs k b (W (some (Sum.inl i)))) ∧
      (∀ j, e (image_class T xs k b (W (some (Sum.inr j)))) =
        -image_class T xs k b (W (some (Sum.inr j)))) := by
  obtain ⟨q,hq,hi⟩ := equivariant_orbit_projection ht
  obtain ⟨n,m,u,hpos,hneg⟩ := split_orbit_coordinates ht
  obtain ⟨W,hw⟩ := linear_model_exists b (parameter_coordinates u) (orbit_base_projection q)
  have h₀ := (base_model_scalar hw hs).symm
  obtain ⟨v,hv⟩ := local_branches_in_coordinates hp hk h₂ he ht.1 hc hq hw
  rw [h₀] at hv
  obtain ⟨_,hP,hN⟩ := signed_linear_model ht hi hpos hneg hw
  refine ⟨n,m,q,u,W,v,hq,hw,h₀,hv,ha.scalar hs,?_,?_⟩
  · intro i
    rw [ha.2,hP]
  · intro j
    rw [ha.2,hN,map_neg]

end BMSZ.Orbit.Eigenflag
