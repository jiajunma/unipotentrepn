import CombUnipotent.Orbit.Eigenflag.TangentCoordinates

/-! # Projections defined only on the Lie algebra -/

noncomputable section

namespace BMSZ.Orbit.Eigenflag
open Module LinearMap ClassicalSpace Levi

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {C : ClassicalSpace V} {T : Module.End ℂ V} {P : Submodule ℂ V}
  {xs : DualPart} {o : Bool} {k i j : ℕ}


variable {D A : Module.End ℂ V}

variable {H F : Module.End ℂ V} {a : ℂ}

variable {w : P →ₗ[ℂ] V ⧸ P}

variable {p : Module.End ℂ V →ₗ[ℂ] orbit_directions C T}

omit [FiniteDimensional ℂ V] in
theorem directions_le (ht : T ∈ C.g) : orbit_directions C T ≤ C.g := by
  intro A h
  obtain ⟨D,hd,rfl⟩ := mem_directions.mp h
  exact C.lie_mem_g hd ht

omit [FiniteDimensional ℂ V] in
/-- Any projection on the Lie algebra in G6 can be used
in the ambient matrix coordinates. -/
theorem extend_projection (ht : T ∈ C.g)
    (q : C.g →ₗ[ℂ] orbit_directions C T)
    (hq : ∀ u : orbit_directions C T, q ⟨u,directions_le ht u.prop⟩ = u) :
    ∃ p, orbit_projection C T p ∧ ∀ x : C.g, p x = q x := by
  obtain ⟨r,hr⟩ := C.g.subtype.exists_leftInverse_of_injective
    (ker_eq_bot.mpr C.g.subtype_injective)
  have he (x : C.g) : r x = x := DFunLike.congr_fun hr x
  have hf (x : C.g) : (q ∘ₗ r) x = q x := by rw [comp_apply,he]
  exact ⟨q ∘ₗ r,fun u ↦ (hf ⟨u,directions_le ht u.prop⟩).trans (hq u),hf⟩

/-- For every projected velocity and scalar, the original
first-order equations have exactly one tangent triple. -/
theorem coordinates_unique (hp : Partition o xs) (hk : 0 < k) (h₂ : second xs ≤ k)
    (he : C.ε = if o then 1 else -1) (ht : T ∈ C.g)
    (hc : HasColumns T (induce o k xs)) (hP : admissible C T xs k P)
    (q : C.g →ₗ[ℂ] orbit_directions C T)
    (hq : ∀ u : orbit_directions C T, q ⟨u,directions_le ht u.prop⟩ = u)
    (u : orbit_directions C T) (a : ℂ) :
    ∃! z : C.g × (P →ₗ[ℂ] V ⧸ P), tangent_equations C T P xs z.1 a z.2 ∧ q z.1 = u := by
  obtain ⟨p,hr,hq'⟩ := extend_projection ht q hq
  obtain ⟨H,hh⟩ := parameter_exists hP.1
  obtain ⟨hs,hin,hout⟩ := tangent_coordinates hp hk h₂ he ht hc hP hh hr
  obtain ⟨⟨⟨A,b,w⟩,hm⟩,hb⟩ := hout (u,a)
  change (p A,b) = (u,a) at hb
  obtain ⟨hu,rfl⟩ := Prod.mk.inj hb
  have hv := (hs _ _ _).mp hm
  refine ⟨(⟨A,hv.1⟩,w),⟨hv,(hq' ⟨A,hv.1⟩).symm.trans hu⟩,?_⟩
  rintro ⟨B,v⟩ ⟨hB,hv'⟩
  have hx := (hs B b v).mpr hB
  have e : (B.val,b,v) = (A,b,w) := congrArg Subtype.val
    (hin (a₁ := ⟨_,hx⟩) (a₂ := ⟨_,hm⟩) (Prod.ext ((hq' B).trans (hv'.trans hu.symm)) rfl))
  exact Prod.ext (Subtype.ext (Prod.mk.inj e).1) (Prod.mk.inj (Prod.mk.inj e).2).2

end BMSZ.Orbit.Eigenflag
