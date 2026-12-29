import CombUnipotent.Orbit.Eigenflag.MiddleMinors
import CombUnipotent.Orbit.Eigenflag.Rigidity
import CombUnipotent.Orbit.Eigenflag.SkewFrame

/-! # Infinitesimal rigidity of the central incidence -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

/-- Every lifted first-order flag at fixed matrix and parameter
has zero Grassmannian velocity. The two frames may be chosen
independently, subject to differentiated orthogonality. -/
theorem infinitesimal_flag (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    {F : Module.End ℂ V} (hi : ∀ u ∈ P, ∀ v ∈ P, C.B (A u) v + C.B u (A v) = 0)
    (ha : ∀ u ∈ P, T (A u) = 0)
    (hf : ∀ u ∈ P, ∀ z ∈ C.B.orthogonal P, C.B (A u) z + C.B u (F z) = 0)
    (hm : ∀ j, minor_equations (middle_map C P (T^j))
      (middle_map C P (T^j * F - A * T^j)) (ranks xs j)) :
    P.mkQ ∘ₗ A ∘ₗ P.subtype = 0 := by
  obtain ⟨D,hd,hf'⟩ := skew_frame C P (A.domRestrict P)
    (fun u v ↦ hi _ u.prop _ v.prop)
  have hv : ∀ u ∈ P, D u = A u := fun u h ↦ hf' ⟨u,h⟩
  have hx := (single_pair_exact hp ht (top_columns hp hk h₂ hc)).mp hP
  have hvel : FlagVelocity C T D (position xs k) P := by
    refine ⟨hd,fun u hu ↦ ?_,middle_velocity_of_minors hd hv hf ?_⟩
    · rw [hv _ hu,ha _ hu]
    · rw [hx.residual]
      exact hm _
  have hz := flag_rigidity hp hk h₂ he ht hc hP hvel
  ext u
  change P.mkQ (A u) = 0
  rw [← hv _ u.prop]
  exact (Submodule.Quotient.mk_eq_zero P).mpr (hz ⟨_,u.prop,rfl⟩)

end BMSZ.Orbit.Eigenflag
